import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Weak.Relative.HigherMoments.Criteria.Proof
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
* `relIidDesignLe_of_scales`: `301 · 10⁷ ((1 + log κ) (J + 1) X₁ + (1 + log q) k (J + 1) X + log (1/ε) / r 0)` random
  gates give relative error `ε`, if the law has `J + 1` scales with the time bound `X` and the smallest rate `r 0`.
  Here `κ` and `N₁` are constants for the start bounds (`StartConst`), and `X₁` is the time bound for the same scales
  that end at `N₁` instead of `n`. `relRandomEdge` is the case of one scale.
* `hsN_annChanW_le`: half this number of random gates brings the squared norm of every PSD matrix within the factor
  `1 + ε` of its value after the global Haar twirl.
* `annK_singlesP_le`: the factor `1 + ε / 3` for the random gates followed by the twirls of all single sites.

**Proof idea.** Each random gate improves exponential bounds on the squared norm at the rate of each scale
(`stepGain_annK`), so the iteration `singlesP_le_of_scales` gives `annK_singlesP_le` for a first part
of the circuit. A second part of the circuit replaces the twirls of the single sites (`hsN_annChanW_le_singles`). The
norm bound for each of two parts of the circuit gives the PSD inequalities (`relIidDesignLe_of_hsN`).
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

/-- After `s ≥ (log (4 B) + 1) (J + 1) X + log (1 / ε) / r 0` gates the factor for the sites that no gate has touched is
at most `1 + ε / 3`. -/
theorem LawScales.prod_le (h : LawScales w J R r X d) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℕ}
    (hs : (Real.log (4 * B) + 1) * ((J + 1) * X) + Real.log (1 / ε) / r 0 ≤ s) :
    ∏ z, (1 + B * (1 - d z / 2) ^ s) ≤ 1 + ε / 3 := by
  have hl0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hterm : ∀ l ∈ Finset.range (J + 1), R (l + 1) * Real.exp (-(r l * s)) ≤ ε / (4 * B) / (J + 1) := by
    intro l hl
    have hl : l ≤ J := by have := Finset.mem_range.1 hl; omega
    have hr := h.rate_pos l hl
    have hR : (0 : ℝ) < R (l + 1) := by exact_mod_cast h.one_le _
    have h1 := iter_log_le (J := J) (by linarith : 1 ≤ 4 * B) (h.one_le (l + 1)) hr hε (h.log_le l hl)
    have h2 : Real.log (1 / ε) / r l ≤ Real.log (1 / ε) / r 0 :=
      div_le_div_of_nonneg_left hl0 (h.rate_pos 0 (Nat.zero_le _)) (h.rate_ge l hl)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl h2).trans hs) hr.le)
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

/-- Three times the number of steps in `singlesP_le_of_scales` is enough for the error `ε / 3`. -/
theorem LawScales.unit_third_le (h : LawScales w J R r X d) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    a + (J + 1) * X + Real.log (1 / (ε / 3)) / r 0 ≤ 3 * (a + (J + 1) * X + Real.log (1 / ε) / r 0) := by
  have hr := h.rate_pos 0 (Nat.zero_le _)
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h4 : 1 / r 0 ≤ X := by
    rw [div_le_iff₀ hr]
    linarith [h.log_le 0 (Nat.zero_le _), Real.log_natCast_nonneg (R (0 + 1))]
  have h5 : Real.log (1 / (ε / 3)) / r 0 = Real.log 3 * (1 / r 0) + Real.log (1 / ε) / r 0 := by
    rw [show 1 / (ε / 3) = 3 * (1 / ε) by field_simp, Real.log_mul (by norm_num) (by positivity)]
    ring
  have h6 : Real.log 3 * (1 / r 0) ≤ 2 * X := mul_le_mul h3 h4 (by positivity) (by norm_num)
  have h7 : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr.le
  have h8 := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (by linarith [h.one_le_X] : 0 ≤ X)
  rw [h5]
  linarith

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

/-- After `1503000000 ((1 + log κ) (J + 1) X₁ + (J + 1) X + log (1 / ε) / r 0)` random gates and the twirls of
all single sites the squared norm of a PSD matrix is at most `1 + ε / 3` times the squared norm after the global
Haar twirl. -/
theorem annK_singlesP_le {q k n N₁ J : ℕ} {κ : ℝ} {w : Edge n → ℝ} {R₁ R : ℕ → ℕ} {r : ℕ → ℝ} {X₁ X : ℝ}
    {d : Fin n → ℝ} {T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : StartConst q k n κ N₁)
    (hR₁ : RateScales N₁ J R₁ r X₁) (hR : ∀ l ≤ J, R₁ l = R l) (hw : LawScales w J R r X d)
    (hT : 1503000000 * ((1 + Real.log κ) * ((J + 1) * X₁) + (J + 1) * X + Real.log (1 / ε) / r 0) ≤ T) {t : ℕ}
    (ht : t ≤ k) {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ}
    (hY : Y.PosSemidef) : annK t _ w Y T (singlesP n) ≤ (1 + ε / 3) * hsN (haarCE t 0 _ Y) := by
  have hpos := fun s => posSemidef_annChanW t 0 (Fin t → Reg n q) w hw.nonneg s hY
  have hidx : ∀ s P, ValidP P → annK t _ w Y s P ≤ κ ^ (nBlocks P - 1) * hsN (haarCE t 0 _ Y) := by
    intro s P hP
    have h := hκ.hsN_partCE_le _ hq ht hP (hpos s)
    rwa [haarCE_annChanW t 0 _ w hw.sum_one] at h
  have htot : ∀ s P, ValidP P → annK t _ w Y s P ≤ κ ^ (2 * N₁) * hsN (haarCE t 0 _ Y) := by
    intro s P hP
    have h := hκ.hsN_partCE_le_total _ hq ht hP (hpos s)
    rwa [haarCE_annChanW t 0 _ w hw.sum_one] at h
  rcases (hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)).eq_or_lt with h0 | h0
  · have h := hidx T _ (validP_singlesP n)
    rwa [← h0, mul_zero] at h ⊢
  have hcount := hw.unit_third_le (mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg hκ.one_le))
    (mul_nonneg (by positivity : (0 : ℝ) ≤ J + 1) (zero_le_one.trans hR₁.one_le_X))) hε hε1
  have h := singlesP_le_of_scales (F := fun s P => (hsN (haarCE t 0 (Fin t → Reg n q) Y))⁻¹ * annK t _ w Y s P)
    (N := T) (ε := ε / 3) hκ.one_le hn hR₁ hw.toRateScales hR
    (fun s P hP => by rw [inv_mul_le_iff₀ h0, mul_comm]; exact hidx s P hP)
    (fun P hP => by rw [inv_mul_le_iff₀ h0, mul_comm]; exact htot 0 P hP)
    (fun s _ l hl => by
      have h1 := (stepGain_annK t (Fin t → Reg n q) hq hw.nonneg hw.sum_one (hw.cut l hl) Y s).affine
        (inv_nonneg.2 h0.le) 0
      rw [mul_div_cancel_left₀ _ two_ne_zero] at h1
      simpa only [add_zero] using h1)
    (by positivity) (by linarith only [hε1]) (by linarith only [hcount, hT])
  rwa [inv_mul_le_iff₀ h0, mul_comm] at h

/-- **Norm bound for random gates with scales.** After
`1504000000 ((1 + log κ) (J + 1) X₁ + (1 + log q) k (J + 1) X + log (1 / ε) / r 0)` random gates, for every `t ≤ k` and
every PSD matrix, the squared norm is at most `1 + ε` times the squared norm after the global Haar twirl. -/
theorem hsN_annChanW_le {q k n N₁ J : ℕ} {κ : ℝ} {w : Edge n → ℝ} {R₁ R : ℕ → ℕ} {r : ℕ → ℝ} {X₁ X : ℝ}
    {d : Fin n → ℝ} {T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : StartConst q k n κ N₁) (hR₁ : RateScales N₁ J R₁ r X₁) (hR : ∀ l ≤ J, R₁ l = R l) (hw : LawScales w J R r X d)
    (hT : 1504000000 * ((1 + Real.log κ) * ((J + 1) * X₁) + (1 + Real.log q) * (k * ((J + 1) * X)) +
      Real.log (1 / ε) / r 0) ≤ T) {t : ℕ} (ht : t ≤ k)
    {Y : Matrix (PReg n q t 0 × (Fin t → Reg n q)) (PReg n q t 0 × (Fin t → Reg n q)) ℂ} (hY : Y.PosSemidef) :
    hsN (annChanW t 0 _ w T Y) ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ (2 * k) := one_le_pow₀ hq1
  have hr := hw.rate_pos 0 (Nat.zero_le _)
  have hL : 0 ≤ Real.log (1 / ε) / r 0 := div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) hr.le
  have hJX : 1 ≤ (J + 1) * X :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg J)) hw.one_le_X
  have hκX : 0 ≤ (1 + Real.log κ) * ((J + 1) * X₁) :=
    mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg hκ.one_le))
      (mul_nonneg (by positivity) (zero_le_one.trans hR₁.one_le_X))
  have hkX : (J + 1) * X ≤ k * ((J + 1) * X) := le_mul_of_one_le_left (zero_le_one.trans hJX) hk1
  have hqX := mul_nonneg (Real.log_natCast_nonneg q) (zero_le_one.trans (hJX.trans hkX))
  have hunit : 1 ≤ (1 + Real.log κ) * ((J + 1) * X₁) + (1 + Real.log q) * (k * ((J + 1) * X)) +
      Real.log (1 / ε) / r 0 := by linarith only [hL, hJX, hκX, hkX, hqX]
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_count (T := T) (A := 1503000000) (B := 3) (by norm_num) (by norm_num)
    hunit (by linarith only [hT, hunit])
  have h1 := annK_singlesP_le (T := a) hq hn hε hε1 hκ hR₁ hR hw (by linarith only [ha, hkX, hqX]) ht hY
  have h2 := hsN_annChanW_le_singles _ hq ht hw.nonneg hw.sum_one
    (fun z => (mul_pos two_pos hr).le.trans (hw.site_ge z)) hw.site_le_one hw.site_le
    (posSemidef_annChanW t 0 _ w hw.nonneg a hY) b
  have hb' : (Real.log (4 * (q : ℝ) ^ (2 * k)) + 1) * ((J + 1) * X) + Real.log (1 / ε) / r 0 ≤ b := by
    refine le_trans ?_ hb
    have h3 : Real.log (4 * (q : ℝ) ^ (2 * k)) + 1 ≤ (3 + 2 * Real.log q) * k := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith only [Real.log_two_lt_d9, hk1]
    have h4 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hJX)
    linarith only [h4, hL, hκX, hqX]
  have hH := hsN_nonneg (haarCE t 0 (Fin t → Reg n q) Y)
  rw [annChanW_add]
  calc _ ≤ _ := h2
    _ ≤ (1 + ε / 3) * ((1 + ε / 3) * hsN (haarCE t 0 _ Y)) :=
        mul_le_mul (hw.prod_le hB hε hε1 hb') h1 (hsN_nonneg _) (by positivity)
    _ ≤ (1 + ε) * hsN (haarCE t 0 _ Y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hε, hε1]) hH

/-- **Relative error for random gates with scales.**
`301 · 10⁷ ((1 + log κ) (J + 1) X₁ + (1 + log q) k (J + 1) X + log (1 / ε) / r 0)` random gates have relative error `ε`
for every `t ≤ k`. The gates are divided into two parts, and `hsN_annChanW_le` is applied to both. -/
theorem relIidDesignLe_of_scales {q k n N₁ J : ℕ} {κ : ℝ} {w : Edge n → ℝ} {R₁ R : ℕ → ℕ} {r : ℕ → ℝ} {X₁ X : ℝ}
    {d : Fin n → ℝ} {T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκ : StartConst q k n κ N₁) (hR₁ : RateScales N₁ J R₁ r X₁) (hR : ∀ l ≤ J, R₁ l = R l) (hw : LawScales w J R r X d)
    (hT : 3010000000 * ((1 + Real.log κ) * ((J + 1) * X₁) + (1 + Real.log q) * (k * ((J + 1) * X)) +
      Real.log (1 / ε) / r 0) ≤ T) {t : ℕ} (ht : t ≤ k) : RelIidDesignLe q t w T ε := by
  have hunit : 1 ≤ (1 + Real.log κ) * ((J + 1) * X₁) + (1 + Real.log q) * (k * ((J + 1) * X)) +
      Real.log (1 / ε) / r 0 := by
    have h1 : 0 ≤ Real.log (1 / ε) / r 0 :=
      div_nonneg (Real.log_nonneg (by rwa [one_le_div hε])) (hw.rate_pos 0 (Nat.zero_le _)).le
    have h2 : 1 ≤ k * ((J + 1) * X) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk)
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg J)) hw.one_le_X)
    have h3 : 0 ≤ (1 + Real.log κ) * ((J + 1) * X₁) :=
      mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg hκ.one_le))
        (mul_nonneg (by positivity) (zero_le_one.trans hR₁.one_le_X))
    linarith only [h1, h2, h3, mul_nonneg (Real.log_natCast_nonneg q) (zero_le_one.trans h2)]
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split_count (T := T) (A := 1504000000) (B := 1504000000) (by norm_num)
    (by norm_num) hunit (by linarith only [hT, hunit])
  refine relIidDesignLe_of_hsN hw.nonneg hw.sum_one hε.le fun s hs Y hY => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact hsN_annChanW_le hq hk hn hε hε1 hκ hR₁ hR hw ha ht hY
  · exact hsN_annChanW_le hq hk hn hε hε1 hκ hR₁ hR hw hb ht hY

/-! ## The two statements -/

/-- **Weak relative-error `k`-designs from random edges**: the proof of `RelRandomEdge`. This is the case of a single
scale of `relIidDesignLe_of_scales`, with the constants of `exists_startConst`. -/
theorem relRandomEdge : RelRandomEdge := by
  intro q k n w c T ε hq hk hn hε hε1 hc hw hT
  refine (isRelativeDesign_randomEdgeLaw_iff (by omega) hw.1 hw.2.1 T k ε).2
    ((forall_relIidDesignLe_iff_weakRelLe (q := q) w T k ε).1 fun t ht => ?_)
  obtain ⟨κ, N₁, hN₁, hκ, hcount⟩ := exists_startConst hq hk hn
  refine relIidDesignLe_of_scales hq hk (by omega) hε hε1 hκ
    (RateScales.single hN₁ (by positivity) (by linarith [hw.le_one hn])) (fun l hl => ?_) (hw.lawScales hn hc)
    (le_trans ?_ hT) ht
  · obtain rfl : l = 0 := by omega
    rfl
  have h1 := one_add_log_le hk (by omega : 1 ≤ n)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  have h3 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have h4 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hlq := half_le_log_q hq
  have h5 : (1 + Real.log κ) * (1 + Real.log N₁) + (1 + Real.log q) * (k * (1 + Real.log n)) + Real.log (1 / ε) ≤
      182 * Real.log q * relCount k n ε := by
    have h6 := mul_le_mul_of_nonneg_left h2 (by linarith only [hlq] : 0 ≤ 1 + Real.log q)
    have h7 : 0 ≤ (k : ℝ) * (3 * (Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)))) :=
      le_trans (by positivity) h2
    have h8 := mul_le_mul_of_nonneg_right hlq h7
    rw [relCount]
    linarith only [h4, h6, h8, hcount, mul_le_mul_of_nonneg_right hlq h3, h3]
  calc _ = 6020000000 / c * ((1 + Real.log κ) * (1 + Real.log N₁) + (1 + Real.log q) * (k * (1 + Real.log n)) +
          Real.log (1 / ε)) := by
        push_cast
        field_simp
        ring
    _ ≤ 6020000000 / c * (182 * Real.log q * relCount k n ε) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 6020000000 * 182 * (Real.log q / c * relCount k n ε) := by ring
    _ ≤ 2 * 10 ^ 12 * (Real.log q / c * relCount k n ε) := by
        have h6 : 0 ≤ relCount k n ε := by linarith only [one_le_three_mul_relCount hk (by omega : 1 ≤ n) hε hε1, h4]
        exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (div_nonneg (by linarith only [hlq]) hc.le) h6)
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
