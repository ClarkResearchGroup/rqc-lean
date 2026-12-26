import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.Merging.CopyChannels
import Designs.Weak.Relative.HigherMoments.Merging.Count
import Designs.Weak.Relative.HigherMoments.RandomEdges.Choi
import Designs.Weak.Relative.HigherMoments.RandomEdges.OneGate
import Designs.Weak.Relative.HigherMoments.RandomEdges.Statement
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites
import Results.Weak.Relative.HigherMoments

/-!
# Weak relative-error `k`-designs from random edges

This file assembles the proofs of `RelRandomEdge` (`Results/Weak/Relative/HigherMoments.lean`) and
`RelRandomEdgeAdaptive` (`Designs/Weak/Relative/HigherMoments/RandomEdges/Statement.lean`).

## Main results

* `relRandomEdge`: `(2 · 10¹² log(q) / c) relCount k n ε` random gates give relative error `ε`, if all cuts have
  weight at least `c`.
* `relRandomEdgeAdaptive`: the same number of gates gives error at most `ε` in every adaptive experiment with at most
  `k` queries of one direction.
* `LawScales`: scales of a law of the pairs of sites. At each scale partitions with many blocks have a larger rate.
* `relIidDesignLe_of_scales`: `11 · 10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1/ε) / r 0)` random gates, with
  `L = log (2 k)`, give relative error `ε`, if the law has `J + 1` scales with the time bound `X` and the smallest rate
  `r 0`. `relRandomEdge` is the case of one scale.
* `hsN_annChanW_le`: `5 · 10¹⁰` times the same quantity is enough to bring the squared norm of every PSD matrix within
  the factor `1 + ε` of its value after the global Haar twirl.
* `annK_singlesP_le`: the factor `1 + ε / 3` for the random gates followed by the twirls of all single sites.

**Proof idea.** Each random gate improves exponential bounds on the squared norm at the rate of each scale
(`stepGain_annK`), and the averages over the random gates act in the same way on every number of copies
(`copyChan_annChanW`). So the norm bound `hsN_partCE_singlesP_le_third`, an induction over the number of copies, gives
`annK_singlesP_le` for a first part of the circuit. A second part of the circuit replaces the twirls of the single sites
(`hsN_annChanW_le_singles`). The norm bound for each of two parts of the circuit gives the PSD inequalities
(`relIidDesignLe_of_hsN`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Scales of a law of the pairs of sites -/

/-- Scales `0, …, J` with the rates `r l` for the law `w` of the pairs of sites, in the sense of `RateScales`. For a
partition with at least `2 R l` blocks the average number of blocks in conflict with a random gate is at least `2 r l`
times the number of blocks. A random gate acts on the site `z` with probability at least `d z ≥ 2 r 0`, and at most
`R (l + 1)` sites have `d z < 2 r (l + 1)`. -/
structure LawScales {n : ℕ} (w : Edge n → ℝ) (J : ℕ) (R : ℕ → ℕ) (r : ℕ → ℝ) (X : ℝ) (d : Fin n → ℝ) : Prop
    extends RateScales n J R r X where
  nonneg : ∀ e, 0 ≤ w e
  sum_one : ∑ e, w e = 1
  cut : ∀ l ≤ J, ∀ P : List (Finset (Fin n)), ValidP P → 2 * R l ≤ nBlocks P →
    2 * r l * nBlocks P ≤ ∑ e, w e * (conflictBlocks P e).card
  site_le : ∀ z, d z ≤ ∑ e : Edge n, w e * ((if e.1.1 = z then 1 else 0) + if e.1.2 = z then 1 else 0)
  site_le_one : ∀ z, d z ≤ 1
  site_ge : ∀ z, 2 * r 0 ≤ d z
  site_card : ∀ l < J, (Finset.univ.filter fun z => d z < 2 * r (l + 1)).card ≤ R (l + 1)

/-- If all cuts have weight at least `c`, then `w` has a single scale with the rate `c / 2`. -/
theorem IsCutBoundE.lawScales {n : ℕ} (hn : 2 ≤ n) {w : Edge n → ℝ} {c : ℝ} (hc : 0 < c) (hw : IsCutBoundE w c) :
    LawScales w 0 (fun l => if l = 0 then 1 else n) (fun _ => c / 2) ((1 + Real.log n) / (c / 2)) fun _ => c where
  toRateScales := RateScales.single (by omega) (by positivity) (by linarith [hw.le_one hn])
  nonneg := hw.1
  sum_one := hw.2.1
  cut l hl P hP h₂ := by
    obtain rfl : l = 0 := by omega
    rw [mul_div_cancel₀ c two_ne_zero]
    exact mul_nBlocks_le_sum_conflictBlocks hw hP (by simpa using h₂)
  site_le := hw.le_site hn
  site_le_one _ := hw.le_one hn
  site_ge _ := (mul_div_cancel₀ c two_ne_zero).le
  site_card l hl := absurd hl (Nat.not_lt_zero l)

section Scales

variable {n J : ℕ} {w : Edge n → ℝ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} {d : Fin n → ℝ}

/-- The sites that no gate has touched after `s` gates, on average and up to constants, sorted by scales. -/
theorem LawScales.sum_pow_le (h : LawScales w J R r X d) (s : ℕ) :
    ∑ z, (1 - d z / 2) ^ s ≤ ∑ l ∈ Finset.range (J + 1), R (l + 1) * Real.exp (-(r l * s)) := by
  classical
  have hpt : ∀ z, (1 - d z / 2) ^ s ≤
      ∑ l ∈ Finset.range (J + 1), if l = J ∨ d z < 2 * r (l + 1) then Real.exp (-(r l * s)) else 0 := by
    intro z
    have hex : ∃ l, l = J ∨ d z < 2 * r (l + 1) := ⟨J, Or.inl rfl⟩
    obtain ⟨l, hl, hmin⟩ : ∃ l, (l = J ∨ d z < 2 * r (l + 1)) ∧ ∀ m < l, ¬ (m = J ∨ d z < 2 * r (m + 1)) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have hlJ : l ≤ J := by
      by_contra hlt
      exact hmin J (by omega) (Or.inl rfl)
    have hd : 2 * r l ≤ d z := by
      rcases l with _ | l
      · exact h.site_ge z
      · exact not_lt.1 fun h' => hmin l (by omega) (Or.inr h')
    have h1 : (1 - d z / 2) ^ s ≤ Real.exp (-(r l * s)) := by
      calc (1 - d z / 2) ^ s ≤ Real.exp (-(d z / 2)) ^ s :=
            pow_le_pow_left₀ (by linarith [h.site_le_one z]) (by linarith [Real.add_one_le_exp (-(d z / 2))]) s
        _ = Real.exp (-(d z / 2 * s)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg s)))
    refine (h1.trans (le_of_eq (ite_eq_left hl).symm)).trans (Finset.single_le_sum
      (f := fun l => if l = J ∨ d z < 2 * r (l + 1) then Real.exp (-(r l * s)) else 0) (fun i _ => ?_)
      (Finset.mem_range.2 (by omega)))
    split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  refine (Finset.sum_le_sum fun z _ => hpt z).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hl := Finset.mem_range.1 hl
  rcases eq_or_ne l J with rfl | hne
  · rw [h.last]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · simp only [hne, false_or]
    exact_mod_cast h.site_card l (by omega)

/-- After `s ≥ log (4 B) / r 0 + (J + 1) X + log (1 / ε) / r 0` gates the factor for the sites that no gate has touched
is at most `1 + ε / 3`. -/
theorem LawScales.prod_le (h : LawScales w J R r X d) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ}
    (hs : Real.log (4 * B) / r 0 + (J + 1) * X + Real.log (1 / ε) / r 0 ≤ s) :
    ∏ z, (1 + B * (1 - d z / 2) ^ s) ≤ 1 + ε / 3 := by
  have hl0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hB0 : 0 ≤ Real.log (4 * B) := Real.log_nonneg (by linarith only [hB])
  have hr0 := h.rate_pos 0 (Nat.zero_le _)
  have hterm : ∀ l ∈ Finset.range (J + 1), R (l + 1) * Real.exp (-(r l * s)) ≤ ε / (4 * B) / (J + 1) := by
    intro l hl
    have hl : l ≤ J := by have := Finset.mem_range.1 hl; omega
    have hr := h.rate_pos l hl
    have hR : (0 : ℝ) < R (l + 1) := by exact_mod_cast h.one_le _
    have h1 := iter_log_le_sum (J := J) (by linarith only [hB] : 1 ≤ 4 * B) (h.one_le (l + 1)) hε
    have hrate : ∀ a : ℝ, 0 ≤ a → a ≤ r l * (a / r 0) := by
      intro a ha
      rw [mul_div_assoc', le_div_iff₀ hr0, mul_comm a]
      exact mul_le_mul_of_nonneg_right (h.rate_ge l hl) ha
    have hscale : J + Real.log (R (l + 1)) ≤ r l * ((J + 1) * X) := by
      have h5 : (0 : ℝ) ≤ J + 1 := by positivity
      have h6 := mul_le_mul_of_nonneg_left (h.log_le l hl) h5
      have h7 := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Real.log_natCast_nonneg (R (l + 1)))
      linarith only [h6, h7]
    have h3 : Real.log (4 * B * (J + 1) * R (l + 1) / ε) ≤ r l * s := by
      have h5 := mul_le_mul_of_nonneg_left hs hr.le
      rw [mul_add, mul_add] at h5
      linarith only [h1, hscale, hrate _ hB0, hrate _ hl0, h5]
    have h4 := Real.exp_le_exp.2 (neg_le_neg h3)
    rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at h4
    refine (mul_le_mul_of_nonneg_left h4 hR.le).trans (le_of_eq ?_)
    field_simp
  have hsum := (h.sum_pow_le s).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  have h5 : ((J + 1 : ℕ) : ℝ) * (ε / (4 * B) / (J + 1)) = ε / (4 * B) := by
    push_cast
    field_simp
  rw [h5] at hsum
  have h6 : B * ∑ z, (1 - d z / 2) ^ s ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hsum (by linarith)).trans (le_of_eq ?_)
    field_simp
  calc ∏ z, (1 + B * (1 - d z / 2) ^ s) ≤ Real.exp (∑ z, B * (1 - d z / 2) ^ s) :=
        Real.prod_one_add_le_exp_sum _ fun z =>
          mul_nonneg (by linarith) (pow_nonneg (by linarith [h.site_le_one z]) s)
    _ ≤ Real.exp (ε / 4) := by
        rw [← Finset.mul_sum]
        exact Real.exp_le_exp.2 h6
    _ ≤ 1 + ε / 3 := by
        have h8 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε / 4) (by rw [abs_of_pos] <;> linarith))).2
        nlinarith only [h8, hε, hε1]

/-- The quantity in the numbers of gates is at least `1`. -/
theorem LawScales.one_le_count (h : LawScales w J R r X d) {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0 := by
  have hr := h.rate_pos 0 (Nat.zero_le _)
  have hlog2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
  have hL := log_two_le_log_two_mul hk
  have hM := log_two_mul_le_mul_min hk hn
  have h1 : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr.le
  have h2 : 1 ≤ ((J : ℝ) + 1) * X :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg J)) h.one_le_X
  have h3 : (69 / 100 : ℝ) * 1 ≤ Real.log (2 * k) * ((J + 1) * X) :=
    mul_le_mul (by linarith only [hlog2, hL]) h2 zero_le_one (by linarith only [hlog2, hL])
  have h4 : (69 / 100 : ℝ) * (69 / 100) ≤ Real.log q * (k * min (Real.log (2 * k)) n) :=
    mul_le_mul (by linarith only [hlog2, hlq]) (by linarith only [hlog2, hL, hM]) (by norm_num)
      (Real.log_natCast_nonneg q)
  have h6 : (47 / 100 : ℝ) ≤ 69 / 100 * (69 / 100) := by norm_num
  have h5 := le_div_self (mul_nonneg (Real.log_natCast_nonneg q) (mul_min_log_nonneg k n)) hr
    (h.rate_le 0 (Nat.zero_le _))
  linarith only [h1, h3, h6.trans h4, h5]

end Scales

/-! ## The norm bound -/

/-- If `T ≥ (A + B + 1) L` with `L ≥ 1`, then `T = a + b` with `a ≥ A L` and `b ≥ B L`. -/
private theorem exists_split_count {A B L : ℝ} {T : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hT : (A + B + 1) * L ≤ T) : ∃ a b : ℕ, T = a + b ∧ A * L ≤ a ∧ B * L ≤ b := by
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ A * L)
  have h3 : B * L ≤ T - ⌈A * L⌉₊ := by linarith
  have h4 : ⌈A * L⌉₊ ≤ T := by
    have h5 : 0 ≤ B * L := by positivity
    exact_mod_cast (by linarith : (⌈A * L⌉₊ : ℝ) ≤ T)
  exact ⟨⌈A * L⌉₊, T - ⌈A * L⌉₊, by omega, Nat.le_ceil _, by rwa [Nat.cast_sub h4]⟩

/-- Removing one copy commutes with the average over one random gate. -/
theorem dropCopy_avgGateCEw {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ)
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (avgGateCEw (t + 1) 0 α w Y) = avgGateCEw t 0 (Reg n q × α) w (dropCopy t α Y) := by
  rw [avgGateCEw_apply, avgGateCEw_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [LinearMap.map_smul, dropCopy_gateCE]

/-- Removing one copy commutes with the average over `s` random gates. -/
theorem dropCopy_annChanW {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (w : Edge n → ℝ) (s : ℕ)
    (Y : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (annChanW (t + 1) 0 α w s Y) = annChanW t 0 (Reg n q × α) w s (dropCopy t α Y) := by
  induction s with
  | zero => rw [annChanW_zero, annChanW_zero]
  | succ s ih => rw [annChanW_succ, annChanW_succ, dropCopy_avgGateCEw, ih]

/-- The average over `s` random gates acts in the same way on every number of copies. -/
theorem copyChan_annChanW {n q : ℕ} {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) (s : ℕ) :
    CopyChan (n := n) (q := q) fun t α _ _ => annChanW t 0 α w s where
  pos := fun t α _ _ _ hY => posSemidef_annChanW t 0 α w hw0 s hY
  haar := fun t α _ _ Y => haarCE_annChanW t 0 α w hw1 s Y
  drop := fun t α _ _ Y => dropCopy_annChanW t α w s Y

/-- After `4 · 10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1 / ε) / r 0)` random gates, `L = log (2 k)`, and
the twirls of all single sites the squared norm of a PSD matrix is at most `1 + ε / 3` times the squared norm after the
global Haar twirl. -/
theorem annK_singlesP_le {q k n J : ℕ} {w : Edge n → ℝ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} {d : Fin n → ℝ} {T : ℕ}
    {ε : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : LawScales w J R r X d)
    (hT : 4 * 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ T) {t : ℕ} (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef) :
    annK t _ w Y T (singlesP n) ≤ (1 + ε / 3) * hsN (haarCE t 0 _ Y) := by
  unfold annK
  refine hsN_partCE_singlesP_le_third (N := T) (Ψ := fun j t α _ _ => annChanW t 0 α w j) hq hk hn hw.toRateScales
    (fun j => copyChan_annChanW hw.nonneg hw.sum_one j) (fun t α _ _ Y j _ l hl => ?_) hε hε1 hT ht
    (Fin t → Reg n q) hY
  have h1 := stepGain_annK t α hq hw.nonneg hw.sum_one (hw.cut l hl) Y j
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h1
  exact h1

/-- **Norm bound for random gates with scales.** After
`5 · 10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1 / ε) / r 0)` random gates, `L = log (2 k)`, for every
`t ≤ k` and every PSD matrix, the squared norm is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_annChanW_le {q k n J : ℕ} {w : Edge n → ℝ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} {d : Fin n → ℝ} {T : ℕ}
    {ε : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : LawScales w J R r X d)
    (hT : 5 * 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ T) {t : ℕ} (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef) :
    hsN (annChanW t 0 _ w T Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ (2 * k) := one_le_pow₀ hq1
  have hr := hw.rate_pos 0 (Nat.zero_le _)
  have hunit := hw.one_le_count hq hk hn hε hε1
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_count (T := T) (A := 4 * 10 ^ 10) (B := 5) (by norm_num) (by norm_num)
    hunit (by linarith only [hT, hunit])
  have h1 := annK_singlesP_le (T := a) hq hk hn hε hε1 hw ha ht hY
  have h2 := hsN_annChanW_le_singles _ hq ht hw.nonneg hw.sum_one
    (fun z => (mul_pos two_pos hr).le.trans (hw.site_ge z)) hw.site_le_one hw.site_le
    (posSemidef_annChanW t 0 _ w hw.nonneg a hY) b
  have hb' : Real.log (4 * (q : ℝ) ^ (2 * k)) / r 0 + (J + 1) * X + Real.log (1 / ε) / r 0 ≤ b := by
    refine le_trans ?_ hb
    have hlq0 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hX1 := hw.one_le_X
    have hL : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr.le
    have hA : 0 ≤ Real.log q * (k * min (Real.log (2 * k)) n) / r 0 :=
      div_nonneg (mul_nonneg hlq0 (mul_min_log_nonneg k n)) hr.le
    -- the term `log 4 / r 0`
    have h3 : 1 / r 0 ≤ X := by
      rw [div_le_iff₀ hr]
      linarith only [hw.log_le 0 (Nat.zero_le _), Real.log_natCast_nonneg (R (0 + 1))]
    have h4 : 2 * Real.log 2 * (1 / r 0) ≤ 2 * X :=
      mul_le_mul (by linarith only [Real.log_two_lt_d9]) h3 (one_div_pos.2 hr).le two_pos.le
    have h5 : X ≤ ((J : ℝ) + 1) * X :=
      le_mul_of_one_le_left (zero_le_one.trans hX1) (le_add_of_nonneg_left (Nat.cast_nonneg J))
    -- the term `2 k log q / r 0`
    have h6 : Real.log q * k / r 0 ≤ Real.log q * (2 * (k * min (Real.log (2 * k)) n)) / r 0 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (natCast_le_two_mul_mul_min hk hn) hlq0) hr.le
    have h7 : Real.log q * (2 * (k * min (Real.log (2 * k)) n)) / r 0 =
        2 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0) := by ring
    have h8 : Real.log (4 * (q : ℝ) ^ (2 * k)) / r 0 = 2 * Real.log 2 * (1 / r 0) + 2 * (Real.log q * k / r 0) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h9 : 69 / 100 * (((J : ℝ) + 1) * X) ≤ Real.log (2 * k) * ((J + 1) * X) :=
      mul_le_mul_of_nonneg_right (by linarith only [log_two_le_log_two_mul hk, Real.log_two_gt_d9])
        (by linarith only [h5, hX1])
    rw [h7] at h6
    rw [h8]
    linarith only [h4, h5, h6, h9, hL, hA, hX1]
  have hH := hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)
  rw [annChanW_add]
  calc _ ≤ _ := h2
    _ ≤ (1 + ε / 3) * ((1 + ε / 3) * hsN (haarCE t 0 _ Y)) :=
        mul_le_mul (hw.prod_le hB hε hε1 hb') h1 (hsN_nonneg _) (by positivity)
    _ ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hε, hε1]) hH

/-- **Relative error for random gates with scales.**
`11 · 10¹⁰ (log q · k min(L, n) / r 0 + L (J + 1) X + log (1 / ε) / r 0)` random gates, `L = log (2 k)`, have relative
error `ε` for every `t ≤ k`. The gates are divided into two parts, and `hsN_annChanW_le` is applied to both. -/
theorem relIidDesignLe_of_scales {q k n J : ℕ} {w : Edge n → ℝ} {R : ℕ → ℕ} {r : ℕ → ℝ} {X : ℝ} {d : Fin n → ℝ}
    {T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : LawScales w J R r X d)
    (hT : 11 * 10 ^ 10 * (Real.log q * (k * min (Real.log (2 * k)) n) / r 0 + Real.log (2 * k) * ((J + 1) * X) +
      Real.log (1 / ε) / r 0) ≤ T) {t : ℕ} (ht : t ≤ k) : RelIidDesignLe q t w T ε := by
  have hunit := hw.one_le_count hq hk hn hε hε1
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_count (T := T) (A := 5 * 10 ^ 10) (B := 5 * 10 ^ 10) (by norm_num)
    (by norm_num) hunit (by linarith only [hT, hunit])
  refine relIidDesignLe_of_hsN hw.nonneg hw.sum_one hε.le fun s hs Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hsN_annChanW_le hq hk hn hε hε1 hw ha ht hY
  · exact hsN_annChanW_le hq hk hn hε hε1 hw hb ht hY

/-! ## The two statements -/

/-- **Weak relative-error `k`-designs from random edges**: the proof of `RelRandomEdge`. This is the case of a single
scale of `relIidDesignLe_of_scales`, with the rate `c / 2`. -/
theorem relRandomEdge : RelRandomEdge := by
  intro q k n w c T ε hq hk hn hε hε1 hc hw hT
  refine (isRelativeDesign_randomEdgeLaw_iff (by omega) hw.1 hw.2.1 T k ε).2
    ((forall_relIidDesignLe_iff_weakRelLe (q := q) w T k ε).1 fun t ht => ?_)
  have hn1 : 1 ≤ n := by omega
  refine relIidDesignLe_of_scales hq hk hn1 hε hε1 (hw.lawScales hn hc) (le_trans ?_ hT) ht
  have h1 := singleScale_count_le hq hk hn1 hε hε1 (half_pos hc)
  have h2 : 0 ≤ Real.log q / c * relCount k n ε :=
    mul_nonneg (div_nonneg (Real.log_natCast_nonneg q) hc.le) (relCount_nonneg k n hε hε1)
  calc _ ≤ 11 * 10 ^ 10 * (3 * (Real.log q * relCount k n ε) / (c / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 66 * 10 ^ 10 * (Real.log q / c * relCount k n ε) := by
        rw [div_div_eq_mul_div]
        ring
    _ ≤ 2 * 10 ^ 12 * (Real.log q / c * relCount k n ε) := mul_le_mul_of_nonneg_right (by norm_num) h2
    _ = _ := by ring

/-- **Adaptive experiments with queries of one direction**: the proof of `RelRandomEdgeAdaptive`, from the lower PSD
inequality of `relRandomEdge`. -/
theorem relRandomEdgeAdaptive : RelRandomEdgeAdaptive := by
  intro q hq
  refine ⟨2 * 10 ^ 12 * Real.log q, by linarith only [half_le_log_q hq], fun k n w c T ε hk hn hε hε1 hc hw hT => ?_⟩
  have h := (forall_relIidDesignLe_iff_weakRelLe (q := q) w T k ε).2
    ((isRelativeDesign_randomEdgeLaw_iff (by omega) hw.1 hw.2.1 T k ε).1
      (relRandomEdge q k n w c T ε hq hk hn hε hε1 hc hw hT))
  refine ⟨fun r hr v hv => ?_, fun r hr v hv => ?_⟩
  · exact wordErrLe_iidLawW_of_choi_lower hw.1 hw.2.1 T true v hv hε.le (h r hr).1
  · exact wordErrLe_iidLawW_of_choi_lower hw.1 hw.2.1 T false v hv hε.le (h r hr).1

end StrongKDesign

end
