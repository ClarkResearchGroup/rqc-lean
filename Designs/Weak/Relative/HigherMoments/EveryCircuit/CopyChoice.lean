import Designs.Weak.Relative.HigherMoments.EveryCircuit.CopyLabels

/-!
# The choice of the copy that is removed

If the mean of `ln (1 + V)` is small on some large regions, then there is a row copy that is contracted with some column
copy on each of these regions, up to a small mean total defect.

## Main results

* `regionV_vecE_eq_refCas`: the Casimir operators `regionV` and `refCas` are the same;
* `log_one_add_mul_le`: `(1 + ln d) c ≤ 3 d ln (1 + c)` for `0 ≤ c ≤ 3 d`;
* `hsRe_refCas_le_regionLog`: so the mean of `V` is at most `3 d / (1 + ln d)` times that of `ln (1 + V)`;
* **`exists_copy_of_regionLog`**: the choice of the copy, by averaging `sum_hsRe_rowOv_ge` over the copies.
-/

open Matrix
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsRe splitReg vecE hsCLM)

variable {n q t : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- The Casimir operator of a region, as an operator on vectors and as a map of matrices. -/
theorem regionV_vecE_eq_refCas (S : Finset (Fin n)) (X : MatA) :
    regionV q t α S (vecE X) = vecE (refCas t α S X) := by
  have he : ∀ M : Matrix (↥S → Fin q) (↥S → Fin q) ℂ, embFst (splitReg S q) M = embFst (regionSplit S) M := fun M =>
    (embedRegion_eq_embFst_splitReg S M).symm.trans (embedRegion_eq_embFst S M)
  rw [regionV_vecE]
  congr 1
  refine congrArg (fun Y : MatA => (((Fintype.card (↥S → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) • Y) ?_
  refine ext_copiesBlock fun a b => ?_
  rw [copiesBlock_blockLift, regionCas_apply]
  simp only [map_sum, copiesBlock_copyComm, he]

omit [DecidableEq α] in
/-- The Casimir operator of a large region is at most `3 t`. -/
theorem hsRe_refCas_le_three_mul (ht : 1 ≤ t) {S : Finset (Fin n)} (hS : 4 * t ^ 2 ≤ Fintype.card (↥S → Fin q))
    (X : MatA) : hsRe X (refCas t α S X) ≤ 3 * t * hsRe X X := by
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  have hN : 4 * (t : ℝ) ^ 2 ≤ Fintype.card (↥S → Fin q) := by exact_mod_cast hS
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = Fintype.card (↥S → Fin q) := ⟨_, rfl⟩
  have h1 : hsRe X (blockLift α (regionCas (regionSplit S)) X) ≤ (2 * t * N + 2 * t * ((t : ℝ) - 1)) * hsRe X X := by
    have h2 : hsRe X X = ∑ a : α, ∑ b : α, hsRe (copiesBlock t a b X) (copiesBlock t a b X) :=
      hsRe_eq_sum_copiesBlock X X
    rw [h2, hsRe_eq_sum_copiesBlock, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [copiesBlock_blockLift, hNdef]
    exact hsRe_regionCas_le (regionSplit S) (copiesBlock t a b X)
  rw [← hNdef] at hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  rw [hsRe_refCas, ← hNdef, inv_mul_le_iff₀ hN0]
  refine h1.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Rqc.hsRe_self_nonneg X)
  have h3 : (t : ℝ) * (4 * (t : ℝ) ^ 2) ≤ t * N := mul_le_mul_of_nonneg_left hN (by positivity)
  have h4 : (t : ℝ) ^ 2 ≤ t ^ 2 * t := le_mul_of_one_le_right (by positivity) ht1
  linarith only [h3, h4, ht1, sq_nonneg (t : ℝ)]

/-- The logarithm is concave. -/
theorem log_one_add_mul_le {d c : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c) (hcd : c ≤ 3 * d) :
    (1 + Real.log d) * c ≤ 3 * d * Real.log (1 + c) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = c / (3 * d) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    exact hcd
  have hθc : θ * (3 * d) = c := by
    rw [hθ]
    exact div_mul_cancel₀ c (by positivity)
  have h1 := rpow_one_add_le_one_add_mul_self (s := 3 * d) (by linarith only [hd]) hθ0 hθ1
  rw [hθc] at h1
  have h2 : θ * Real.log (1 + 3 * d) ≤ Real.log (1 + c) := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) h1
  have h3 : 1 + Real.log d ≤ Real.log (1 + 3 * d) := by
    have h4 : 1 + Real.log d = Real.log (Real.exp 1 * d) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hd0.ne', Real.log_exp]
    rw [h4]
    refine Real.log_le_log (by positivity) ?_
    have h5 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hd0.le
    linarith only [h5]
  have h6 := mul_le_mul_of_nonneg_left h3 hθ0
  have h7 := mul_le_mul_of_nonneg_left (h6.trans h2) (show 0 ≤ 3 * d by positivity)
  refine le_trans (le_of_eq ?_) h7
  rw [← hθc]
  ring

/-- **The mean of `V`** is bounded by the mean of its logarithm, because `V ≤ 3 t`. -/
theorem hsRe_refCas_le_regionLog (ht : 1 ≤ t) {S : Finset (Fin n)} (hS : 4 * t ^ 2 ≤ Fintype.card (↥S → Fin q))
    (X : MatA) : (1 + Real.log t) * hsRe X (refCas t α S X) ≤
      3 * t * (⟪vecE X, regionLog q t α 1 S (vecE X)⟫_ℂ).re := by
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  have hV := isSelfAdjoint_regionV (q := q) (t := t) (α := α) S
  have hsmul : ∀ (a : ℝ) (T : OpSpace n q t α →L[ℂ] OpSpace n q t α) (y : OpSpace n q t α),
      (⟪y, (a • T) y⟫_ℂ).re = a * (⟪y, T y⟫_ℂ).re := fun a T y => by
    change (⟪y, ((a : ℝ) : ℂ) • T y⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul]
  have h := Rqc.re_inner_le_of_eigenvectors (A := regionV q t α S) (S := (1 + Real.log t) • regionV q t α S)
    (T := (3 * (t : ℝ)) • regionLog q t α 1 S) hV ((IsSelfAdjoint.all (1 + Real.log (t : ℝ))).smul hV)
    ((IsSelfAdjoint.all (3 * (t : ℝ))).smul (isSelfAdjoint_regionLog 1 S)) ((Commute.refl _).smul_left _)
    (((Commute.refl _).cfc_real _).smul_left _) (fun c y hy0 hy => by
      have hc := Rqc.eigenvalue_nonneg_of_nonneg (regionV_nonneg S) hy0 hy
      have hy2 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy0) 2
      have hc3 : c ≤ 3 * t := by
        obtain ⟨Y, rfl⟩ : ∃ Y : MatA, vecE Y = y := (vecE (ι := PReg n q t 0 × α)).surjective y
        have h1 := hsRe_refCas_le_three_mul ht hS Y
        rw [← Rqc.re_inner_vecE, ← regionV_vecE_eq_refCas, Rqc.re_inner_of_eigenvector hy] at h1
        have h2 : hsRe Y Y = ‖vecE Y‖ ^ 2 := (norm_vecE_sq Y).symm
        rw [h2] at h1
        exact le_of_mul_le_mul_right h1 hy2
      rw [hsmul, hsmul, Rqc.re_inner_of_eigenvector hy,
        Rqc.re_inner_of_eigenvector (regionLog_apply_of_eigenvector hy 1), ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (log_one_add_mul_le ht1 hc hc3) hy2.le) (vecE X)
  rw [hsmul, hsmul, regionV_vecE_eq_refCas, Rqc.re_inner_vecE] at h
  exact h

/-- **The choice of the copy.** If the means of `ln (1 + V)` on the large regions `R 0, …, R (G - 1)` add up to at most
`2 A`, then for some row copy the total defect of the overlap on these regions is small. -/
theorem exists_copy_of_regionLog (ht : 1 ≤ t) {G : ℕ} {R : ℕ → Finset (Fin n)}
    (hR : ∀ i < G, 4 * t ^ 2 ≤ Fintype.card (↥(R i) → Fin q)) (X : MatA) {A : ℝ}
    (hA : ∑ i ∈ Finset.range G, (⟪vecE X, regionLog q t α 1 (R i) (vecE X)⟫_ℂ).re ≤ 2 * A * hsN X) :
    ∃ c : Fin t, ∑ i ∈ Finset.range G, (hsN X - hsRe X (rowOv t α (R i) c X)) ≤
      (G / (4 * t) + 3 * A / (1 + Real.log t)) * hsN X := by
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
  have hl : 0 < 1 + Real.log t := by linarith only [Real.log_nonneg ht1]
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, x = hsN X := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact hsN_nonneg X
  have hxx : hsRe X X = x := hx.symm
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun i => hsRe X (refCas t α (R i) X) := ⟨_, rfl⟩
  rw [← hx] at hA ⊢
  have h1 : ∀ i ∈ Finset.range G, ∑ c, (x - hsRe X (rowOv t α (R i) c X)) ≤ 1 / 4 * x + 1 / 2 * r i := fun i hi => by
    have hN := hR i (Finset.mem_range.1 hi)
    have hN' : 4 * (t : ℝ) ^ 2 ≤ Fintype.card (↥(R i) → Fin q) := by exact_mod_cast hN
    have h2 := sum_hsRe_rowOv_ge (α := α) (g := R i) (lt_of_lt_of_le (by positivity) hN) X
    rw [hxx] at h2
    have h3 : (t : ℝ) * (t - 1) / Fintype.card (↥(R i) → Fin q) ≤ 1 / 4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hN')]
      linarith only [hN', ht0]
    have h4 := mul_le_mul_of_nonneg_right h3 hx0
    have h5 : r i = hsRe X (refCas t α (R i) X) := by rw [hr]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h5]
    linarith only [h2, h4]
  have h2 : (1 + Real.log t) * ∑ i ∈ Finset.range G, r i ≤ 3 * t * (2 * A * x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by positivity))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hr]
    exact hsRe_refCas_le_regionLog ht (hR i (Finset.mem_range.1 hi)) X
  have h3 : ∑ i ∈ Finset.range G, r i ≤ 3 * t * (2 * A * x) / (1 + Real.log t) := by
    rw [le_div_iff₀ hl, mul_comm]
    exact h2
  have h4 : ∑ c : Fin t, ∑ i ∈ Finset.range G, (x - hsRe X (rowOv t α (R i) c X)) ≤
      ∑ _c : Fin t, (G / (4 * t) + 3 * A / (1 + Real.log t)) * x := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans (le_of_eq ?_)
    field_simp
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h4
  exact ⟨c, hc⟩

end StrongKDesign

end
