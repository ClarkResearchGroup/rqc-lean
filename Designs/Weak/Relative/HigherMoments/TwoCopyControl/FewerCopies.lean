import Results.Definitions.Equivalence
import Results.SpectralGap

/-!
# A bound for `k + 1` copies is one for `k` copies

Let `ν` and `ν'` be measures on the unitary group. If the averages of `(U^{⊗(k+1)} ⊗ 1) X (U^{⊗(k+1)} ⊗ 1)†` over `ν`
and `ν'` differ by at most `√C ‖X‖` in the Hilbert–Schmidt norm for every `X`, then the same bound holds for `k` copies.
The proof takes `X = 1 ⊗ Y` with the identity on the additional copy: its average is `1 ⊗` the average of `Y`.

## Main results

* `moment_succ_one_kronecker`: the average of `1 ⊗ Y`.
* **`sqNorm_moment_sub_le_of_succ`**, `sqNorm_moment_sub_le_of_le`: the bound for fewer copies.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (moment tensorPow)

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {k : ℕ}

/-- The first of `k + 1` copies, and the other copies with the reference. -/
def headCopyEquiv (k : ℕ) (ι R : Type) : (Fin (k + 1) → ι) × R ≃ ι × ((Fin k → ι) × R) where
  toFun x := (x.1 0, (Fin.tail x.1, x.2))
  invFun y := (Fin.cons y.1 y.2.1, y.2.2)
  left_inv x := Prod.ext (Fin.cons_self_tail x.1) rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] [Fintype R] in
theorem tensorPow_succ_kronecker_one (U : Matrix ι ι ℂ) :
    tensorPow (k + 1) U ⊗ₖ (1 : Matrix R R ℂ) =
      (U ⊗ₖ (tensorPow k U ⊗ₖ (1 : Matrix R R ℂ))).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R) := by
  ext a b
  simp only [tensorPow, kroneckerMap_apply, Matrix.of_apply, Matrix.submatrix_apply, Fin.prod_univ_succ, mul_assoc]
  rfl

/-- The average of `1 ⊗ Y` over `k + 1` copies is `1 ⊗` the average of `Y` over `k` copies. -/
theorem moment_succ_one_kronecker (ν : Measure (UG ι)) (Y : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ) :
    moment ν (k + 1) (((1 : Matrix ι ι ℂ) ⊗ₖ Y).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R)) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ moment ν k Y).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R) := by
  ext a b
  rw [Matrix.submatrix_apply, kroneckerMap_apply]
  simp only [moment, Matrix.of_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  beta_reduce
  have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  rw [tensorPow_succ_kronecker_one, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU, Matrix.submatrix_apply,
    kroneckerMap_apply]

omit [DecidableEq R] in
theorem sqNorm_one_kronecker {κ : Type} [Fintype κ] (Y : Matrix κ κ ℂ) (e : (Fin (k + 1) → ι) × R ≃ ι × κ) :
    sqNorm (((1 : Matrix ι ι ℂ) ⊗ₖ Y).submatrix e e) = Fintype.card ι * sqNorm Y := by
  unfold sqNorm
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.mul_one]
  have h : ∀ M : Matrix (ι × κ) (ι × κ) ℂ, (M.submatrix e e).trace = M.trace := fun M =>
    Equiv.sum_comp e fun i => M i i
  rw [h, trace_kronecker, trace_one, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- **A bound for `k + 1` copies is one for `k` copies.** -/
theorem sqNorm_moment_sub_le_of_succ [Nonempty ι] {ν ν' : Measure (UG ι)} {C : ℝ}
    (h : ∀ X : Matrix ((Fin (k + 1) → ι) × R) ((Fin (k + 1) → ι) × R) ℂ,
      sqNorm (moment ν (k + 1) X - moment ν' (k + 1) X) ≤ C * sqNorm X)
    (Y : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ) : sqNorm (moment ν k Y - moment ν' k Y) ≤ C * sqNorm Y := by
  have h1 := h (((1 : Matrix ι ι ℂ) ⊗ₖ Y).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R))
  have e : ((1 : Matrix ι ι ℂ) ⊗ₖ moment ν k Y).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R) -
      ((1 : Matrix ι ι ℂ) ⊗ₖ moment ν' k Y).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ (moment ν k Y - moment ν' k Y)).submatrix (headCopyEquiv k ι R) (headCopyEquiv k ι R) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, kroneckerMap_apply, mul_sub]
  rw [moment_succ_one_kronecker, moment_succ_one_kronecker, e, sqNorm_one_kronecker, sqNorm_one_kronecker,
    mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast Fintype.card_pos)

/-- **A bound for `k` copies is one for `j ≤ k` copies.** -/
theorem sqNorm_moment_sub_le_of_le [Nonempty ι] {ν ν' : Measure (UG ι)} {C : ℝ} {j : ℕ} (hjk : j ≤ k)
    (h : ∀ X : Matrix ((Fin k → ι) × R) ((Fin k → ι) × R) ℂ, sqNorm (moment ν k X - moment ν' k X) ≤ C * sqNorm X) :
    ∀ Y : Matrix ((Fin j → ι) × R) ((Fin j → ι) × R) ℂ, sqNorm (moment ν j Y - moment ν' j Y) ≤ C * sqNorm Y := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (sqNorm_moment_sub_le_of_succ h)

end StrongKDesign

end
