import Mathlib.Data.Matrix.Block
import RqcLean.Matrix.Basic
import RqcLean.Matrix.HilbertSchmidt.Projection
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The off-diagonal block of a positive semidefinite matrix

`GramTriple A Z B` says that the block matrix with rows `(A, Z)` and `(Zᴴ, B)` is positive semidefinite. Then the
Hilbert–Schmidt norm of `Z` is at most the geometric mean of those of `A` and `B`. The property is stable under
simultaneous Kraus maps `A ↦ ∑ P_i A P_iᴴ`, `Z ↦ ∑ P_i Z R_iᴴ`, `B ↦ ∑ R_i B R_iᴴ`, so the bound holds after any number
of them.

## Main results

* `gramTriple_self`: `GramTriple X X X` for `X ⪰ 0`;
* `GramTriple.add`, `GramTriple.smul`, **`GramTriple.kraus`**;
* **`GramTriple.sq_hsRe_le`**: `(‖Z‖²)² ≤ ‖A‖² ‖B‖²` for the Hilbert–Schmidt norm.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The block matrix with rows `(A, Z)` and `(Zᴴ, B)` is positive semidefinite. -/
def GramTriple (A Z B : Matrix ι ι ℂ) : Prop := (fromBlocks A Z Zᴴ B).PosSemidef

omit [Fintype ι] [DecidableEq ι] in
/-- The block matrix with four equal blocks `X ⪰ 0` is positive semidefinite. -/
theorem gramTriple_self {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : GramTriple X X X := by
  have h : fromBlocks X X Xᴴ X = X.submatrix (Sum.elim id id) (Sum.elim id id) := by
    rw [hX.isHermitian.eq]
    ext (i | i) (j | j) <;> rfl
  unfold GramTriple
  rw [h]
  exact hX.submatrix _

namespace GramTriple

variable {A Z B A' Z' B' : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_left (h : GramTriple A Z B) : A.PosSemidef := by
  have h1 : (fromBlocks A Z Zᴴ B).submatrix Sum.inl Sum.inl = A := rfl
  rw [← h1]
  exact PosSemidef.submatrix h _

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_right (h : GramTriple A Z B) : B.PosSemidef := by
  have h1 : (fromBlocks A Z Zᴴ B).submatrix Sum.inr Sum.inr = B := rfl
  rw [← h1]
  exact PosSemidef.submatrix h _

omit [Fintype ι] [DecidableEq ι] in
theorem add (h : GramTriple A Z B) (h' : GramTriple A' Z' B') : GramTriple (A + A') (Z + Z') (B + B') := by
  have h1 : fromBlocks (A + A') (Z + Z') (Z + Z')ᴴ (B + B') = fromBlocks A Z Zᴴ B + fromBlocks A' Z' Z'ᴴ B' := by
    rw [Matrix.conjTranspose_add, Matrix.fromBlocks_add]
  unfold GramTriple
  rw [h1]
  exact PosSemidef.add h h'

omit [Fintype ι] [DecidableEq ι] in
theorem smul (h : GramTriple A Z B) {c : ℝ} (hc : 0 ≤ c) :
    GramTriple ((c : ℂ) • A) ((c : ℂ) • Z) ((c : ℂ) • B) := by
  have h1 : fromBlocks ((c : ℂ) • A) ((c : ℂ) • Z) ((c : ℂ) • Z)ᴴ ((c : ℂ) • B) = (c : ℂ) • fromBlocks A Z Zᴴ B := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.fromBlocks_smul]
  unfold GramTriple
  rw [h1]
  exact PosSemidef.smul h (Complex.zero_le_real.2 hc)

omit [DecidableEq ι] in
/-- One term of a simultaneous Kraus map. -/
theorem conj (h : GramTriple A Z B) (P R : Matrix ι ι ℂ) :
    GramTriple (P * A * Pᴴ) (P * Z * Rᴴ) (R * B * Rᴴ) := by
  have h1 := PosSemidef.mul_mul_conjTranspose_same h (fromBlocks P 0 0 R)
  have h2 : fromBlocks P 0 0 R * fromBlocks A Z Zᴴ B * (fromBlocks P 0 0 R)ᴴ =
      fromBlocks (P * A * Pᴴ) (P * Z * Rᴴ) (P * Z * Rᴴ)ᴴ (R * B * Rᴴ) := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h2] at h1
  exact h1

omit [DecidableEq ι] in
/-- **Simultaneous Kraus maps** preserve the property. -/
theorem kraus (h : GramTriple A Z B) {κ : Type*} (s : Finset κ) (P R : κ → Matrix ι ι ℂ) :
    GramTriple (∑ i ∈ s, P i * A * (P i)ᴴ) (∑ i ∈ s, P i * Z * (R i)ᴴ) (∑ i ∈ s, R i * B * (R i)ᴴ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact gramTriple_self PosSemidef.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.conj (P i) (R i)).add ih

/-- **The norm of the off-diagonal block.** -/
theorem sq_hsRe_le (h : GramTriple A Z B) : hsRe Z Z ^ 2 ≤ hsRe A A * hsRe B B := by
  have hA := h.posSemidef_left
  have hB := h.posSemidef_right
  have h0 : ∀ w : ℝ, fromBlocks ((w : ℂ) • (1 : Matrix ι ι ℂ)) 0 0 1 * fromBlocks A Z Zᴴ B *
      (fromBlocks ((w : ℂ) • (1 : Matrix ι ι ℂ)) 0 0 1)ᴴ =
      fromBlocks ((w : ℂ) • (w : ℂ) • A) ((w : ℂ) • Z) ((w : ℂ) • Zᴴ) B := fun w => by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  have hM : ∀ w : ℝ, (fromBlocks ((w : ℂ) • (w : ℂ) • A) ((w : ℂ) • Z) ((w : ℂ) • Zᴴ) B).PosSemidef := fun w => by
    rw [← h0 w]
    exact PosSemidef.mul_mul_conjTranspose_same h _
  have htr : ∀ C D E F : Matrix ι ι ℂ, (fromBlocks C D E F).trace = C.trace + F.trace := fun C D E F => by
    simp [Matrix.trace, Fintype.sum_sum_type]
  -- the trace of the products for `w` and `-w`
  have h1 : ∀ w : ℝ, 0 ≤ w ^ 2 * w ^ 2 * hsRe A A - 2 * w ^ 2 * hsRe Z Z + hsRe B B := fun w => by
    have h2 := re_trace_mul_nonneg (hM w) (hM (-w))
    have h3 : (A * A).trace.re = hsRe A A := by rw [hsRe, hA.isHermitian.eq]
    have h4 : (B * B).trace.re = hsRe B B := by rw [hsRe, hB.isHermitian.eq]
    have h5 : (Zᴴ * Z).trace.re = hsRe Z Z := rfl
    have h6 : (Z * Zᴴ).trace.re = hsRe Z Z := by rw [Matrix.trace_mul_comm, h5]
    rw [fromBlocks_multiply, htr] at h2
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, h3, h4, h5, h6] at h2
    linarith only [h2]
  have h2 : ∀ x : ℝ, 0 ≤ hsRe A A * (x * x) + -2 * hsRe Z Z * x + hsRe B B := fun x => by
    rcases le_total 0 x with hx | hx
    · have h3 := h1 (Real.sqrt x)
      rw [Real.sq_sqrt hx] at h3
      linarith only [h3]
    · have h3 := mul_nonneg (hsRe_self_nonneg A) (mul_self_nonneg x)
      have h4 := mul_nonneg (hsRe_self_nonneg Z) (neg_nonneg.2 hx)
      linarith only [h3, h4, hsRe_self_nonneg B]
  have h3 := discrim_le_zero h2
  unfold discrim at h3
  linarith only [h3]

end GramTriple

end Rqc

end
