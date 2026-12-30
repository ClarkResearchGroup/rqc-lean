import Designs.Constants.Basic
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Strong.Additive.HigherMoments.Matchings.Law
import Designs.Strong.Additive.HigherMoments.Matchings.Middle
import Designs.Strong.Relative.Contraction
import Designs.Strong.Relative.MatchingDesign
import Designs.Strong.Relative.Matchings.LayerNorm
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.Matchings.IdleSite
import Designs.Weak.Relative.HigherMoments.Merging.CopyChannels
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Results.Weak.Relative.HigherMoments
import RqcLean.Channel.HSToRelativeError

/-!
# Weak relative-error `k`-designs from random matchings

One random matching improves an exponential bound in the merging argument at a constant rate
(`stepGain_matchOut`), and the average over random matchings acts in the same way on every number of
copies (`copyChan_matchOut`). So the induction over the number of copies
(`hsN_partCE_singlesP_le_third`) applies, and a number of layers of order
`k min(L, n) + L log n + log (1 / ε)`, `L = log (2 k)`, replaces the same number of windows.

## Main results

* **`hsN_matchOut_le`**: after `1490 · 10⁹ log(q) relCount k n ε` layers the squared norm of a PSD
  matrix is at most `1 + ε` times its squared norm after the global Haar twirl. This holds for every
  `n ≥ 2`, also for odd `n`.
* **`relMatching : RelMatching`**: `5 · 10¹⁴ log(q) relCount k n ε` layers are a weak `k`-design
  with relative error `ε`. The layers are divided into two parts, and `hsN_matchOut_le` is applied
  to both.
* **`relMatchingRate : RelMatchingRate`**: the term `log (1 / ε) / log (1 / r)` for every
  `r > 2 / (q² + 1)` and many sites. The first and the last layers are a burn-in with error `1`, and the
  layers between them contract at the rate `r` (`exists_layerAvg_norm`).
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw)

variable {n q : ℕ}

/-! ## Counting -/

/-- `log(q) relCount k n ε` is at least `1/6`. -/
theorem one_le_six_mul_log_mul_relCount {k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ 6 * (Real.log q * relCount k n ε) := by
  have h1 := one_le_three_mul_relCount hk hn hε hε1
  have h2 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have h3 := mul_le_mul_of_nonneg_right (half_le_log_q hq)
    (by linarith only [h1, h2] : 0 ≤ relCount k n ε)
  linarith only [h1, h2, h3]

/-- The number of layers after which an idle site costs a factor of at most `1 + ε / 3`. -/
theorem pow_div_pow_le_third {k m : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hm : (2 * k * Real.log q + Real.log 3 + Real.log (1 / ε)) / Real.log 2 ≤ m) :
    (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m ≤ ε / 3 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : (0 : ℝ) < (q : ℝ) ^ (2 * k) := pow_pos hq0 _
  have hε' : 0 < 1 / ε := one_div_pos.2 hε
  rw [div_le_iff₀ (Real.log_pos one_lt_two)] at hm
  have h1 : (q : ℝ) ^ (2 * k) * (3 * (1 / ε)) ≤ (2 : ℝ) ^ m := by
    refine (Real.log_le_log_iff (mul_pos hQ (mul_pos three_pos hε')) (pow_pos two_pos m)).1 ?_
    rw [Real.log_mul hQ.ne' (mul_pos three_pos hε').ne', Real.log_mul three_ne_zero hε'.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hm]
  have h2 : (2 : ℝ) ^ m ≤ (n : ℝ) ^ m := pow_le_pow_left₀ two_pos.le hn2 m
  rw [div_le_iff₀ (pow_pos hn0 m)]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg hε.le three_pos.le : 0 ≤ ε / 3)
  have e : ε / 3 * ((q : ℝ) ^ (2 * k) * (3 * (1 / ε))) = (q : ℝ) ^ (2 * k) := by
    calc ε / 3 * ((q : ℝ) ^ (2 * k) * (3 * (1 / ε))) = (q : ℝ) ^ (2 * k) * (ε * (1 / ε)) := by ring
      _ = (q : ℝ) ^ (2 * k) := by rw [mul_one_div_cancel hε.ne', mul_one]
  rw [e] at h3
  exact h3

/-! ## The norm bound -/

/-- Removing one copy commutes with the average over `s` random matchings. -/
theorem dropCopy_matchOut (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ)
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (matchOut (t + 1) 0 α n s Y) = matchOut t 0 (Reg n q × α) n s (dropCopy t α Y) := by
  rw [matchOut_apply, matchOut_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.map_smul_of_tower, dropCopy_chanList]

/-- The average over `s` random matchings acts in the same way on every number of copies. -/
theorem copyChan_matchOut (s : ℕ) :
    CopyChan (n := n) (q := q) fun t α _ _ => matchOut t 0 α n s where
  pos := fun t α _ _ _ hY => posSemidef_matchOut t 0 α s hY
  haar := fun t α _ _ Y => haarCE_matchOut t 0 α s Y
  drop := fun t α _ _ Y => dropCopy_matchOut t α s Y

/-- After `1483 · 10⁹ log(q) relCount k n ε` layers and the twirls of all single sites the squared
norm of a PSD matrix is at most `1 + ε / 3` times its squared norm after the global Haar twirl. -/
theorem hsN_partCE_singlesP_matchOut_le {k s : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hs : 1483 * 10 ^ 9 * (Real.log q * relCount k n ε) ≤ s) {t : ℕ}
    (ht : t ≤ k) (α : Type) [Fintype α] [DecidableEq α]
    {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) :
    hsN (partCE t α (singlesP n) (matchOut t 0 α n s Y)) ≤ (1 + ε / 3) * hsN (haarCE t 0 α Y) := by
  have hn1 : 1 ≤ n := by omega
  have hR : RateScales n 0 (fun l => if l = 0 then 1 else n) (fun _ => 1 / 8)
      ((1 + Real.log n) / (1 / 8)) := RateScales.single hn1 (by norm_num) (by norm_num)
  have hstep : ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ), ∀ j < s, ∀ l : ℕ, l ≤ 0 →
      StepGain (1 / 8 : ℝ) (2 * if l = 0 then 1 else n)
        (fun P => hsN (partCE t α P (matchOut t 0 α n j Y)))
        fun P => hsN (partCE t α P (matchOut t 0 α n (j + 1) Y)) := by
    intro t α _ _ Y j _ l hl
    obtain rfl : l = 0 := by omega
    rw [ite_eq_left rfl, mul_one]
    exact stepGain_matchOut t α hq Y j
  have hbound : 4 * 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / (1 / 8) +
      Real.log (2 * k) * ((((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / (1 / 8))) +
      Real.log (1 / ε) / (1 / 8)) ≤ (s : ℝ) := by
    have h1 := singleScale_count_le hq hk hn1 hε hε1 (by norm_num : (0 : ℝ) < 1 / 8)
    have h2 := mul_nonneg (Real.log_natCast_nonneg q) (relCount_nonneg k n hε hε1)
    have e : 3 * (Real.log q * relCount k n ε) / (1 / 8) = 24 * (Real.log q * relCount k n ε) := by
      ring
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    rw [e]
    linarith only [h2, hs]
  exact hsN_partCE_singlesP_le_third (J := 0) (N := s) (Ψ := fun j t α _ _ => matchOut t 0 α n j)
    hq hk hn1 hR (fun j => copyChan_matchOut j) hstep hε hε1 hbound ht α hY

/-- **Norm bound for random matchings.** After `1490 · 10⁹ log(q) relCount k n ε` layers, for every
`t ≤ k` and every PSD matrix, the squared norm is at most `1 + ε` times the squared norm after the
global Haar twirl. -/
theorem hsN_matchOut_le {k a : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (ha : 1490 * 10 ^ 9 * (Real.log q * relCount k n ε) ≤ a) {t : ℕ} (ht : t ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) :
    hsN (matchOut t 0 α n a Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  have hu := one_le_six_mul_log_mul_relCount hq hk (by omega : 1 ≤ n) hε hε1
  -- the number of layers for the twirls of the single sites
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 * k * Real.log q + Real.log 3 + Real.log (1 / ε) := ⟨_, rfl⟩
  have hlq := half_le_log_q hq
  have hlq0 : 0 ≤ Real.log q := by linarith only [hlq]
  have hE : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hD0 : 0 ≤ D := by
    have h1 : 0 ≤ 2 * (k : ℝ) * Real.log q := mul_nonneg (by positivity) hlq0
    linarith only [hD, h1, h30, hE]
  have hDu : D ≤ 20 * (Real.log q * relCount k n ε) := by
    have h1 := mul_le_mul_of_nonneg_left (natCast_le_two_mul_mul_min hk (by omega : 1 ≤ n)) hlq0
    have h2 := mul_le_mul_of_nonneg_right hlq hE
    have h3 : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (three_pos : (0 : ℝ) < 3)
      linarith only [h]
    have h4 := mul_nonneg hlq0 hE
    have h5 := mul_nonneg hlq0 (log_two_mul_mul_log_nonneg k n)
    have h6 := mul_nonneg hlq0 (mul_min_log_nonneg k n)
    rw [relCount] at hu ⊢
    linarith only [hD, hu, h1, h2, h3, h4, h5, h6]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈D / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm1 : D / Real.log 2 ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 3 / 2 * D + 1 := by
    have h1 : (m : ℝ) < D / Real.log 2 + 1 := by
      rw [hm]
      exact Nat.ceil_lt_add_one (div_nonneg hD0 hl2.le)
    have h2 : D / Real.log 2 ≤ 3 / 2 * D := by
      rw [div_le_iff₀ hl2]
      have h3 :=
          mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9] : 2 / 3 ≤ Real.log 2) hD0
      linarith only [h3]
    linarith only [h1, h2]
  have hma : m + 1 ≤ a := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ a := by
      push_cast
      linarith only [hm2, hDu, hu, ha]
    exact_mod_cast h1
  obtain ⟨s, rfl⟩ : ∃ s, a = s + (m + 1) := ⟨a - (m + 1), by omega⟩
  have hs : 1483 * 10 ^ 9 * (Real.log q * relCount k n ε) ≤ s := by
    push_cast at ha
    linarith only [hm2, hDu, hu, ha]
  have h1 := hsN_partCE_singlesP_matchOut_le hq hk hn hε hε1 hs ht α hY
  have h2 := hsN_matchOut_succ_le t α
    (by omega : 1 ≤ q) ht (by omega : 1 ≤ n) (posSemidef_matchOut t 0 α s hY) m
  have h3 : (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m ≤ ε / 3 := by
    rw [hD] at hm1
    exact pow_div_pow_le_third (by omega) hn hε hm1
  have hH := hsN_nonneg (haarCE t 0 α Y)
  rw [matchOut_add]
  calc hsN (matchOut t 0 α n (m + 1) (matchOut t 0 α n s Y)) ≤ _ := h2
    _ ≤ (1 + ε / 3) * ((1 + ε / 3) * hsN (haarCE t 0 α Y)) :=
        mul_le_mul (by linarith only [h3]) h1 (hsN_nonneg _) (by positivity)
    _ = ((1 + ε / 3) * (1 + ε / 3)) * hsN (haarCE t 0 α Y) := (mul_assoc _ _ _).symm
    _ ≤ (1 + ε) * hsN (haarCE t 0 α Y) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hε, hε1]) hH

/-! ## The averaged channel -/

/-- **The averaged channel of random matching layers is self-adjoint**: the reversed gate list has
the same law. -/
theorem hsRe_matchOut (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (T : ℕ)
    (X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    Rqc.hsRe X (matchOut t 0 α n T Y) = Rqc.hsRe (matchOut t 0 α n T X) Y := by
  have h1 : ∀ X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      Rqc.hsRe X (matchOut t 0 α n T Y) =
      matchAvg n T fun l => Rqc.hsRe X (chanList t 0 α l Y) := fun X Y =>
    re_trace_mul_matchOut t 0 α T X.conjTranspose Y
  have h2 : ∀ l : List (Edge n),
      Rqc.hsRe X (chanList t 0 α l.reverse Y) = Rqc.hsRe Y (chanList t 0 α l X) := fun l => by
    rw [hsRe_chanList, List.reverse_reverse]
    exact Rqc.hsRe_symm _ _
  have h3 := matchAvg_reverse (T := T) fun l : List (Edge n) => Rqc.hsRe X (chanList t 0 α l Y)
  have h4 : (matchAvg n T fun l => Rqc.hsRe X (chanList t 0 α l.reverse Y)) =
      matchAvg n T fun l => Rqc.hsRe Y (chanList t 0 α l X) := congrArg (matchAvg n T) (funext h2)
  calc Rqc.hsRe X (matchOut t 0 α n T Y) = matchAvg n T fun l => Rqc.hsRe X (chanList t 0 α l Y) :=
        h1 X Y
    _ = matchAvg n T fun l => Rqc.hsRe X (chanList t 0 α l.reverse Y) := h3.symm
    _ = matchAvg n T fun l => Rqc.hsRe Y (chanList t 0 α l X) := h4
    _ = Rqc.hsRe Y (matchOut t 0 α n T X) := (h1 Y X).symm
    _ = Rqc.hsRe (matchOut t 0 α n T X) Y := Rqc.hsRe_symm _ _

/-- Weak relative error of `T` random matching layers, from the two PSD inequalities for the
averaged channel. -/
theorem isRelativeDesign_matchingSchedule_of {k T : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (h : ∀ t ≤ k,
      (matchOut t 0 (PReg n q t 0) n T (bellOmega (PReg n q t 0)) -
        ((1 - ε : ℝ) : ℂ) • haarCE t 0 (PReg n q t 0) (bellOmega (PReg n q t 0))).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • haarCE t 0 (PReg n q t 0) (bellOmega (PReg n q t 0)) -
        matchOut t 0 (PReg n q t 0) n T (bellOmega (PReg n q t 0))).PosSemidef) :
    IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε := by
  refine (isRelativeDesign_scheduleLaw_iff hq (matchingSchedule n T) k ε).2 fun t ht => ?_
  have hM : secChoi t 0 (cAvg (randLaw q (matchingSchedule n T))) =
      matchOut t 0 (PReg n q t 0) n T (bellOmega (PReg n q t 0)) := by
    rw [randLaw_matchingSchedule, secChoi_matchLaw, secChoi_matchAvgC]
  have hH : secChoi t 0 (cAvg (haarLaw : Avg n q)) =
      haarCE t 0 (PReg n q t 0) (bellOmega (PReg n q t 0)) :=
    (secChoi_haarLaw t 0).trans (secChoi_haarAvgC n q t 0)
  unfold SecRelLower SecRelUpper
  rw [hM, hH]
  exact h t ht

/-- The two PSD inequalities for `a + b` layers, if `a` layers and `b` layers each bring the squared norm of every PSD
matrix to at most `1 + ε` times its squared norm after the global Haar twirl. -/
theorem matchOut_sandwich_of_hsN {t a b : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (matchOut t 0 α n a Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y))
    (hb : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (matchOut t 0 α n b Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y))
    {Ω : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hΩ : Ω.PosSemidef) :
    (matchOut t 0 α n (a + b) Ω - ((1 - ε : ℝ) : ℂ) • haarCE t 0 α Ω).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • haarCE t 0 α Ω - matchOut t 0 α n (a + b) Ω).PosSemidef :=
  relSandwich_of_hsN (M := matchOut t 0 α n (a + b)) (M₁ := matchOut t 0 α n a)
    (M₂ := matchOut t 0 α n b) (N₂ := matchOut t 0 α n b)
    (isCondExp_haarCE t 0 α) (matchOut_add t 0 α a b) (hsRe_matchOut t α b)
    (fun _ hX => posSemidef_matchOut t 0 α (a + b) hX)
    (matchOut_haarCE t 0 α (a + b)) (haarCE_matchOut t 0 α a) (haarCE_matchOut t 0 α b)
    (fun _ _ X hA hB => matchOut_mul_mul_of_haarCE_fixed t 0 α (a + b) hA hB X) hε ha hb hΩ

/-! ## The two theorems -/

/-- **Weak relative-error `k`-designs from random matchings**: the proof of `RelMatching`. -/
theorem relMatching : RelMatching := by
  intro q k n T ε hq hk hn hε hε1 hT
  have hu := one_le_six_mul_log_mul_relCount hq hk (by omega : 1 ≤ n) hε hε1
  rw [mul_assoc (5 * 10 ^ 14 : ℝ)] at hT
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = Real.log q * relCount k n ε := ⟨_, rfl⟩
  rw [← hu'] at hu hT
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈1490 * 10 ^ 9 * u⌉₊ := ⟨_, rfl⟩
  have ha1 : 1490 * 10 ^ 9 * u ≤ a := by
    rw [ha]
    exact Nat.le_ceil _
  have ha2 : (a : ℝ) < 1490 * 10 ^ 9 * u + 1 := by
    rw [ha]
    exact Nat.ceil_lt_add_one (by linarith only [hu])
  have haT : a + a ≤ T := by
    have h : ((a + a : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith only [ha2, hT, hu]
    exact_mod_cast h
  obtain ⟨b, rfl⟩ : ∃ b, T = a + b := ⟨T - a, by omega⟩
  have hab : a ≤ b := by omega
  have hb1 : 1490 * 10 ^ 9 * u ≤ b := ha1.trans (by exact_mod_cast hab)
  rw [hu'] at ha1 hb1
  refine isRelativeDesign_matchingSchedule_of (by omega) fun t ht => ?_
  exact matchOut_sandwich_of_hsN hε.le (fun _ hY => hsN_matchOut_le hq hk hn hε hε1 ha1 ht (PReg n q t 0) hY)
    (fun _ hY => hsN_matchOut_le hq hk hn hε hε1 hb1 ht (PReg n q t 0) hY) (posSemidef_bellOmega (PReg n q t 0))

/-- **A burn-in on both sides.** If `a` layers at most double the squared norm after the global
twirl, for PSD matrices, and the averaged layer contracts at the rate `r`, then `a + (j + a)` layers
approximate the global twirl on PSD matrices with relative error `r ^ j`. -/
theorem abs_hsRe_matchOut_sub_le {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {r : ℝ}
    (hr : 0 ≤ r)
    (hlayer : ∀ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      hsN (layerAvg t 0 α X - haarCE t 0 α X) ≤ r ^ 2 * hsN (X - haarCE t 0 α X)) {a : ℕ}
    (ha : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (matchOut t 0 α n a Y) ≤ (1 + 1) * hsN (haarCE t 0 α Y)) (j : ℕ)
    {Y Z : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hY : Y.PosSemidef) (hZ : Z.PosSemidef) :
    |Rqc.hsRe Z (matchOut t 0 α n (a + (j + a)) Y) - Rqc.hsRe (haarCE t 0 α Z) (haarCE t 0 α Y)| ≤
      r ^ j * (hsNorm (haarCE t 0 α Z) * hsNorm (haarCE t 0 α Y)) := by
  have hF := isCondExp_haarCE (n := n) (q := q) t 0 α
  have hFM := fun X => haarCE_matchOut (n := n) (q := q) t 0 α a X
  have hrj : 0 ≤ r ^ j := pow_nonneg hr j
  -- the two outer parts
  have hA := relSandwich_hsNorm_sub_le hF hFM zero_le_one (ha Z hZ)
  have hB := relSandwich_hsNorm_sub_le hF hFM zero_le_one (ha Y hY)
  rw [Real.sqrt_one, one_mul] at hA hB
  obtain ⟨A, hAdef⟩ : ∃ A, A = matchOut t 0 α n a Z := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = matchOut t 0 α n a Y := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = matchOut t 0 α n j B := ⟨_, rfl⟩
  have hFA : haarCE t 0 α A = haarCE t 0 α Z := by rw [hAdef, haarCE_matchOut]
  have hFB : haarCE t 0 α B = haarCE t 0 α Y := by rw [hBdef, haarCE_matchOut]
  have hFC : haarCE t 0 α C = haarCE t 0 α Y := by rw [hCdef, haarCE_matchOut, hFB]
  rw [← hAdef] at hA
  rw [← hBdef] at hB
  -- the middle part contracts
  have hC : hsNorm (C - haarCE t 0 α Y) ≤ r ^ j * hsNorm (B - haarCE t 0 α Y) := by
    have h := hsN_matchOut_sub_haarCE_le_of_layer hlayer j (B - haarCE t 0 α Y)
    have e : matchOut t 0 α n j (B - haarCE t 0 α Y) - haarCE t 0 α (B - haarCE t 0 α Y) =
        C - haarCE t 0 α Y := by
      rw [map_sub, map_sub, matchOut_haarCE, hF.idem, hFB, sub_self, sub_zero, ← hCdef]
    rw [e] at h
    calc hsNorm (C - haarCE t 0 α Y) ≤ Real.sqrt ((r ^ j) ^ 2 * hsN (B - haarCE t 0 α Y)) :=
          Real.sqrt_le_sqrt h
      _ = r ^ j * hsNorm (B - haarCE t 0 α Y) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrj]
          rfl
  -- the pairing
  have hM : matchOut t 0 α n (a + (j + a)) Y = matchOut t 0 α n a C := by
    rw [matchOut_add, matchOut_add, hCdef, hBdef]
  have e1 : Rqc.hsRe A (haarCE t 0 α Y) = Rqc.hsRe (haarCE t 0 α Z) (haarCE t 0 α Y) := by
    rw [← hFA, Rqc.hsRe_condExp hF, hF.idem]
  have e2 : Rqc.hsRe (haarCE t 0 α Z) C = Rqc.hsRe (haarCE t 0 α Z) (haarCE t 0 α Y) := by
    rw [← hFC, ← Rqc.hsRe_condExp hF, hF.idem]
  have e : Rqc.hsRe Z (matchOut t 0 α n (a + (j + a)) Y) - Rqc.hsRe (haarCE t 0 α Z)
      (haarCE t 0 α Y) =
      Rqc.hsRe (A - haarCE t 0 α Z) (C - haarCE t 0 α Y) := by
    rw [hM, hsRe_matchOut, ← hAdef, Rqc.hsRe_sub_left, Rqc.hsRe_sub_right, Rqc.hsRe_sub_right,
      e1, e2]
    ring
  rw [e]
  calc |Rqc.hsRe (A - haarCE t 0 α Z) (C - haarCE t 0 α Y)| ≤
        hsNorm (A - haarCE t 0 α Z) * hsNorm (C - haarCE t 0 α Y) := abs_re_trace_le _ _
    _ ≤ hsNorm (haarCE t 0 α Z) * (r ^ j * hsNorm (haarCE t 0 α Y)) :=
        mul_le_mul hA (hC.trans (mul_le_mul_of_nonneg_left hB hrj)) (hsNorm_nonneg _)
          (hsNorm_nonneg _)
    _ = r ^ j * (hsNorm (haarCE t 0 α Z) * hsNorm (haarCE t 0 α Y)) := by ring

/-- The two PSD inequalities for `a + (j + a)` layers, under the hypotheses of
`abs_hsRe_matchOut_sub_le`. -/
theorem matchOut_sandwich_of_rate {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {r ε : ℝ}
    (hr : 0 ≤ r) {a j : ℕ} (hrj : r ^ j ≤ ε)
    (hlayer : ∀ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      hsN (layerAvg t 0 α X - haarCE t 0 α X) ≤ r ^ 2 * hsN (X - haarCE t 0 α X))
    (ha : ∀ Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, Y.PosSemidef →
      hsN (matchOut t 0 α n a Y) ≤ (1 + 1) * hsN (haarCE t 0 α Y))
    {Ω : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hΩ : Ω.PosSemidef) :
    (matchOut t 0 α n (a + (j + a)) Ω - ((1 - ε : ℝ) : ℂ) • haarCE t 0 α Ω).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • haarCE t 0 α Ω - matchOut t 0 α n (a + (j + a)) Ω).PosSemidef := by
  refine relSandwich_of_hsRe (M := matchOut t 0 α n (a + (j + a))) (isCondExp_haarCE t 0 α)
    (fun _ hX => posSemidef_matchOut t 0 α (a + (j + a)) hX) (matchOut_haarCE t 0 α (a + (j + a)))
    (fun _ _ X hA hB => matchOut_mul_mul_of_haarCE_fixed t 0 α (a + (j + a)) hA hB X)
    (fun Y Z hY hZ => ?_) hΩ
  refine (abs_hsRe_matchOut_sub_le hr hlayer ha j hY hZ).trans ?_
  exact mul_le_mul_of_nonneg_right hrj (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))

/-- **The rate of the error for many sites**: the proof of `RelMatchingRate`. -/
theorem relMatchingRate : RelMatchingRate := by
  intro q r hq hr hr1
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hρ : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  obtain ⟨n₁, hnorm⟩ := exists_layerAvg_norm hq hr
  refine ⟨max n₁ 2, fun n k ε hn hk hε hε1 T hT => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hu := one_le_six_mul_log_mul_relCount hq hk (by omega : 1 ≤ n) one_pos le_rfl
  rw [mul_assoc (10 ^ 15 : ℝ)] at hT
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = Real.log q * relCount k n 1 := ⟨_, rfl⟩
  rw [← hu'] at hu hT
  have hE : 0 ≤ Real.log (1 / ε) / Real.log (1 / r) :=
    div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hρ.le
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = ⌈1490 * 10 ^ 9 * u⌉₊ := ⟨_, rfl⟩
  have ha1 : 1490 * 10 ^ 9 * u ≤ a := by
    rw [ha]
    exact Nat.le_ceil _
  have ha2 : (a : ℝ) < 1490 * 10 ^ 9 * u + 1 := by
    rw [ha]
    exact Nat.ceil_lt_add_one (by linarith only [hu])
  have haT : a + a ≤ T := by
    have h : ((a + a : ℕ) : ℝ) ≤ T := by
      push_cast
      linarith only [ha2, hT, hu, hE]
    exact_mod_cast h
  obtain ⟨j, rfl⟩ : ∃ j, T = a + (j + a) := ⟨T - (a + a), by omega⟩
  have hj : Real.log (1 / ε) / Real.log (1 / r) ≤ j := by
    push_cast at hT
    linarith only [ha2, hT, hu]
  have hrj : r ^ j ≤ ε := by
    refine (Real.log_le_log_iff (pow_pos hr0 j) hε).1 ?_
    rw [div_le_iff₀ hρ, one_div, one_div, Real.log_inv, Real.log_inv] at hj
    rw [Real.log_pow]
    linarith only [hj]
  rw [hu'] at ha1
  refine isRelativeDesign_matchingSchedule_of (by omega) fun t ht => ?_
  exact matchOut_sandwich_of_rate hr0.le hrj (hnorm n hn1 t 0 (PReg n q t 0))
    (fun _ hX => hsN_matchOut_le hq hk hn2 one_pos le_rfl ha1 ht (PReg n q t 0) hX)
    (posSemidef_bellOmega (PReg n q t 0))

end StrongKDesign

end
