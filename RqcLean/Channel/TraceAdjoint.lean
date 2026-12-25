import RqcLean.Matrix.Functions.SquareRoot

/-!
# The adjoint of a linear map on matrices for the trace pairing

`dualOf Λ` is the linear map on observables with `tr (dualOf Λ M · X) = tr (M · Λ X)`.

## Main results

* `trace_dualOf_mul`: the defining identity;
* `dualOf_sum`, `dualOf_one`: `dualOf Λ` is additive, and unital if `Λ` preserves the trace;
* `posSemidef_dualOf`: `dualOf Λ` is positive if `Λ` is.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Heisenberg dual of `Λ`: `tr (dualOf Λ M · X) = tr (M · Λ X)`. -/
def dualOf (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (M * Λ (single j i 1)).trace

theorem trace_dualOf_mul (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M X : Matrix ι ι ℂ) :
    (dualOf Λ M * X).trace = (M * Λ X).trace := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Matrix.mul_sum, trace_sum]
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : single j i (X j i) = X j i • single j i (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_comm]
  rfl

theorem dualOf_sum {Ω : Type*} [Fintype Ω] (Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M : Ω → Matrix ι ι ℂ) :
    ∑ o, dualOf Λ (M o) = dualOf Λ (∑ o, M o) := by
  ext i j
  simp only [dualOf, Matrix.sum_apply, of_apply, Matrix.sum_mul, trace_sum]

theorem dualOf_one {Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (htr : ∀ X, (Λ X).trace = X.trace) :
    dualOf Λ 1 = 1 := by
  refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
  rw [trace_dualOf_mul, Matrix.one_mul, Matrix.one_mul, htr]

theorem posSemidef_dualOf {Λ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hpos : ∀ X, X.PosSemidef → (Λ X).PosSemidef)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : (dualOf Λ M).PosSemidef := by
  have key : ∀ v : ι → ℂ, star v ⬝ᵥ (dualOf Λ M *ᵥ v) = (M * Λ (vecMulVec v (star v))).trace := fun v => by
    rw [← trace_dualOf_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hnn : ∀ v : ι → ℂ, 0 ≤ (M * Λ (vecMulVec v (star v))).trace := fun v => by
    have hY := hpos _ (posSemidef_vecMulVec_self_star v)
    have hR : (Rqc.msqrt M)ᴴ = Rqc.msqrt M := Rqc.msqrt_conjTranspose M
    have h := (hY.conjTranspose_mul_mul_same (Rqc.msqrt M)).trace_nonneg
    rwa [hR, Matrix.trace_mul_cycle, Rqc.msqrt_mul_msqrt_of_posSemidef hM] at h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => by rw [key]; exact hnn v
  have hstar : ∀ X : Matrix ι ι ℂ, X.PosSemidef → star (M * Λ X).trace = (M * Λ X).trace := fun X hX => by
    rw [← trace_conjTranspose, conjTranspose_mul, (hpos X hX).isHermitian.eq, hM.isHermitian.eq,
      Matrix.trace_mul_comm]
  refine (isSymmetric_toEuclideanLin_iff.1 ?_)
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro w
  set v : ι → ℂ := w.ofLp with hv
  have hw : inner ℂ (toEuclideanLin (dualOf Λ M) w) w = star (star v ⬝ᵥ (dualOf Λ M *ᵥ v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [toLpLin_apply, ← hv]
    rw [star_dotProduct, star_star, dotProduct_comm]
  rw [hw, key, hstar _ (posSemidef_vecMulVec_self_star v)]
  exact hstar _ (posSemidef_vecMulVec_self_star v)

end Rqc
