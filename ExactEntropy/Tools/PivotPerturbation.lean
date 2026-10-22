import RqcLean.Matrix.Pivot
import RqcLean.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Perturbative algebra of the Schur pivot of `1 + C`

For `C` a small Hermitian perturbation (`|x† C x| ≤ ε |x|²`, `ε < 1`) the pivot of `1 + C` is
`π_k(1 + C) = 1 + C_kk − |b|² + b† C' b − b† C'² (1 + C')⁻¹ b`, with `C' = C_[k]` the top-left block and `b` the part of
column `k` above the diagonal.  The generic block algebra (`topLeft`, `colAbove`, `schurPivot`) is in `RqcLean.Matrix.Pivot`.

* `PivotPerturbation.two_mul_re_dotProduct_le`: `2 t Re(x† y) ≤ t² |x|² + |y|²`;
* `PivotPerturbation.det_one_add_ne_zero`: `1 + A` is invertible when `|x† A x| ≤ ε |x|²`, `ε < 1`;
* `PivotPerturbation.remainder_bounds`: `0 ≤ b† A² (1 + A)⁻¹ b ≤ |A b|²/(1 − ε)`;
* `PivotPerturbation.schurPivot_one_add_sub_one`: the Schur-complement identity above.
-/

open Matrix Rqc

namespace PivotPerturbation

section generic

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `2 t Re(x† y) ≤ t² |x|² + |y|²` -/
lemma two_mul_re_dotProduct_le (x y : n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * (star x ⬝ᵥ y).re ≤ t ^ 2 * ∑ i, ‖x i‖ ^ 2 + ∑ i, ‖y i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (star x i * y i).re ≤ ‖x i‖ * ‖y i‖ := by
    calc (star x i * y i).re ≤ ‖star x i * y i‖ := Complex.re_le_norm _
      _ = ‖x i‖ * ‖y i‖ := by rw [norm_mul, Pi.star_apply, norm_star]
  nlinarith [sq_nonneg (t * ‖x i‖ - ‖y i‖), mul_le_mul_of_nonneg_left h1 ht]

/-- `1 + A` is invertible when `|x† A x| ≤ ε |x|²` with `ε < 1` -/
lemma det_one_add_ne_zero (A : Matrix n n ℂ) {ε : ℝ} (hε1 : ε < 1)
    (hq : ∀ x : n → ℂ, |(star x ⬝ᵥ A *ᵥ x).re| ≤ ε * ∑ i, ‖x i‖ ^ 2) : (1 + A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := (exists_mulVec_eq_zero_iff).2 h
  have h0 : star v ⬝ᵥ (1 + A) *ᵥ v = 0 := by rw [hAv, dotProduct_zero]
  rw [add_mulVec, one_mulVec, dotProduct_add] at h0
  have h1 := congrArg Complex.re h0
  rw [Complex.add_re, re_star_dotProduct_self, Complex.zero_re] at h1
  have h2 := hq v
  have hS := sum_norm_sq_nonneg v
  have hS0 : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have := neg_abs_le (star v ⬝ᵥ A *ᵥ v).re
    nlinarith
  apply hv
  ext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).1 hS0 i (Finset.mem_univ _)
  simpa using this

/-- `0 ≤ b† A² (1+A)⁻¹ b ≤ |A b|² / (1 − ε)` for Hermitian `A` with `|x† A x| ≤ ε |x|²`, `ε < 1` -/
lemma remainder_bounds (A : Matrix n n ℂ) (hH : Matrix.IsHermitian A) {ε : ℝ} (hε1 : ε < 1)
    (hq : ∀ x : n → ℂ, |(star x ⬝ᵥ A *ᵥ x).re| ≤ ε * ∑ i, ‖x i‖ ^ 2) (b : n → ℂ) :
    0 ≤ (star b ⬝ᵥ (A * A * (1 + A)⁻¹) *ᵥ b).re ∧
      (star b ⬝ᵥ (A * A * (1 + A)⁻¹) *ᵥ b).re ≤ (∑ i, ‖(A *ᵥ b) i‖ ^ 2) / (1 - ε) := by
  have hdet : IsUnit (1 + A).det := isUnit_iff_ne_zero.2 (det_one_add_ne_zero A hε1 hq)
  have h1 : (1 + A) * (1 + A)⁻¹ = 1 := mul_nonsing_inv _ hdet
  have h2 : (1 + A)⁻¹ * (1 + A) = 1 := nonsing_inv_mul _ hdet
  set B := 1 + A with hB
  set Bi := B⁻¹
  have hcomm : A * Bi = Bi * A := by
    have hAB : A * B = B * A := by rw [hB]; noncomm_ring
    calc A * Bi = Bi * B * A * Bi := by rw [h2, Matrix.one_mul]
      _ = Bi * (A * B) * Bi := by rw [hAB]; simp only [Matrix.mul_assoc]
      _ = Bi * A * (B * Bi) := by simp only [Matrix.mul_assoc]
      _ = Bi * A := by rw [h1, Matrix.mul_one]
  set w := A *ᵥ b with hw
  set z := Bi *ᵥ w with hz
  have hBz : B *ᵥ z = w := by rw [hz, mulVec_mulVec, h1, one_mulVec]
  have e1 : (A * A * Bi) *ᵥ b = A *ᵥ z := by
    rw [Matrix.mul_assoc, hcomm, hz, hw, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have e2 : star b ⬝ᵥ A *ᵥ z = star w ⬝ᵥ z := by
    rw [dotProduct_mulVec, hw, star_mulVec, hH.eq]
  have e3 : star w ⬝ᵥ z = star z ⬝ᵥ B *ᵥ z := by
    rw [← hBz, star_mulVec, ← dotProduct_mulVec]
    congr 2
    rw [hB, conjTranspose_add, conjTranspose_one, hH.eq]
  have hRw : star b ⬝ᵥ (A * A * Bi) *ᵥ b = star w ⬝ᵥ z := by rw [e1, e2]
  have hR : star b ⬝ᵥ (A * A * Bi) *ᵥ b = star z ⬝ᵥ z + star z ⬝ᵥ A *ᵥ z := by
    rw [hRw, e3, hB, add_mulVec, one_mulVec, dotProduct_add]
  set Z := ∑ i, ‖z i‖ ^ 2
  set W := ∑ i, ‖w i‖ ^ 2
  set R := (star b ⬝ᵥ (A * A * Bi) *ᵥ b).re with hRdef
  have hZ : 0 ≤ Z := sum_norm_sq_nonneg z
  have hlow : (1 - ε) * Z ≤ R := by
    rw [hRdef, hR, Complex.add_re, re_star_dotProduct_self]
    have := hq z
    have := neg_abs_le (star z ⬝ᵥ A *ᵥ z).re
    nlinarith
  have hs : 0 < 1 - ε := by linarith
  refine ⟨le_trans (mul_nonneg hs.le hZ) hlow, ?_⟩
  have hamgm := two_mul_re_dotProduct_le w z (le_of_lt (one_div_pos.2 hs))
  rw [← hRw, ← hRdef] at hamgm
  rw [le_div_iff₀ hs]
  -- `2R/s ≤ W/s² + Z`, `s Z ≤ R`
  have key : 2 * R * (1 - ε) ≤ W + Z * (1 - ε) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hamgm (sq_nonneg (1 - ε))
    field_simp at this
    nlinarith
  nlinarith

end generic

/-- Schur-complement identity for any `Ct` with `1 + C'` invertible:
`π_k(1 + Ct) − 1 = Ct_kk − |b|² + b† C' b − b† C'² (1 + C')⁻¹ b` (real parts) -/
theorem schurPivot_one_add_sub_one {d : ℕ} (k : ℕ) (hk : k < d) (Ct : Matrix (Fin d) (Fin d) ℂ)
    (hdet : (1 + topLeft k hk.le Ct).det ≠ 0) :
    schurPivot k hk (1 + Ct) - 1 =
      (Ct ⟨k, hk⟩ ⟨k, hk⟩).re - ∑ i, ‖colAbove k hk Ct i‖ ^ 2
        + (star (colAbove k hk Ct) ⬝ᵥ topLeft k hk.le Ct *ᵥ colAbove k hk Ct).re
        - (star (colAbove k hk Ct) ⬝ᵥ (topLeft k hk.le Ct * topLeft k hk.le Ct *
            (1 + topLeft k hk.le Ct)⁻¹) *ᵥ colAbove k hk Ct).re := by
  unfold schurPivot
  rw [topLeft_one_add, colAbove_one_add]
  set C' := topLeft k hk.le Ct
  set b := colAbove k hk Ct
  have h1 : (1 + C') * (1 + C')⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hinv : (1 + C')⁻¹ = 1 - C' + C' * C' * (1 + C')⁻¹ := by
    generalize (1 + C')⁻¹ = X at h1 ⊢
    have : C' * C' * X = (C' - 1) * ((1 + C') * X) + X := by noncomm_ring
    rw [this, h1]
    noncomm_ring
  conv_lhs => rw [hinv]
  rw [add_mulVec, sub_mulVec, one_mulVec, dotProduct_add, dotProduct_sub]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.add_re, Complex.one_re,
    re_star_dotProduct_self]
  ring

end PivotPerturbation

#print axioms PivotPerturbation.det_one_add_ne_zero
#print axioms PivotPerturbation.remainder_bounds
#print axioms PivotPerturbation.schurPivot_one_add_sub_one
