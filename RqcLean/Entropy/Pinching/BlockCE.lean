import RqcLean.Entropy.Pinching.BlockSum
import RqcLean.Entropy.Pinching.Binary

/-!
# Complementary blocks, and relative entropy to a conditional expectation without a trace condition

## Main results

* `proj_mul_compl`, `compl_mul_proj`, `compl_mul_compl`: products of an idempotent `Q` and `1 − Q`;
* `IsCondExp.Drel_nonneg_of_posDef`: `0 ≤ D(A‖E A)` for a conditional expectation `E` and `A ≻ 0` of any trace;
* `IsCondExp.Drel_le_trace_mul_log`: `D(A‖E A) ≤ tr A · log r` for `A ≻ 0` when `X ≤ r · E X` for all `X ⪰ 0`.

The block conditional expectation of a projection and the relative entropies of blocks `PρP` are in
`Misc/RqcLean/Entropy/BlockCE.lean`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## The two blocks of an idempotent -/

/-- `Q (1 − Q) = 0` for an idempotent `Q`. -/
theorem proj_mul_compl {Q : Mat} (hQQ : Q * Q = Q) : Q * (1 - Q) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]

/-- `(1 − Q) Q = 0` for an idempotent `Q`. -/
theorem compl_mul_proj {Q : Mat} (hQQ : Q * Q = Q) : (1 - Q) * Q = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self]

/-- `(1 − Q)² = 1 − Q` for an idempotent `Q`. -/
theorem compl_mul_compl {Q : Mat} (hQQ : Q * Q = Q) : (1 - Q) * (1 - Q) = 1 - Q := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self, sub_zero]

/-! ## Relative entropy of positive definite matrices of any trace -/

/-- `0 ≤ D(A ‖ E A)` for a conditional expectation `E` and `A ≻ 0` (no trace condition). -/
theorem IsCondExp.Drel_nonneg_of_posDef {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {A : Mat} (hA : A.PosDef) :
    0 ≤ Drel A (E A) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Drel, Matrix.trace]
  have ht : 0 < A.trace.re := (Complex.pos_iff.mp hA.trace_pos).1
  have hti : 0 < (A.trace.re)⁻¹ := inv_pos.2 ht
  have hN : ((A.trace.re)⁻¹ • A).PosDef := hA.smul hti
  have h1 : ((A.trace.re)⁻¹ • A).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have h2 : (E ((A.trace.re)⁻¹ • A)).trace.re = 1 := by rw [hE.trace]; exact h1
  have h := Drel_nonneg hN.posSemidef (hE.posDef hN) h1 h2
  rw [hE.Drel_smul hA.isHermitian hti] at h
  exact (mul_nonneg_iff_of_pos_left hti).1 h

/-- `D(A ‖ E A) ≤ tr A · log r` for a conditional expectation `E` with `X ≤ r · E X` for all `X ⪰ 0`, and `A ≻ 0`
(no trace condition). -/
theorem IsCondExp.Drel_le_trace_mul_log {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) {A : Mat} (hA : A.PosDef) {r : ℝ}
    (hr : 0 < r) (hidx : ∀ X : Mat, X.PosSemidef → (r • E X - X).PosSemidef) :
    Drel A (E A) ≤ A.trace.re * Real.log r := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Drel, Matrix.trace]
  have ht : 0 < A.trace.re := (Complex.pos_iff.mp hA.trace_pos).1
  have hti : 0 < (A.trace.re)⁻¹ := inv_pos.2 ht
  have hN : ((A.trace.re)⁻¹ • A).PosDef := hA.smul hti
  have h1 : ((A.trace.re)⁻¹ • A).trace.re = 1 := by
    rw [trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have h := Drel_le_log hN (hE.posDef hN) h1 hr (hidx _ hN.posSemidef)
  rw [hE.Drel_smul hA.isHermitian hti] at h
  calc Drel A (E A) = A.trace.re * ((A.trace.re)⁻¹ * Drel A (E A)) := by
        rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    _ ≤ A.trace.re * Real.log r := mul_le_mul_of_nonneg_left h ht.le

end Rqc

end
