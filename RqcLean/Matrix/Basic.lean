import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order

/-!
# Basic facts on traces of complex matrices

* `Rqc.mul_pow_succ_eq`, `Rqc.trace_pow_mul_comm`: `(PQ)^{n+1} = P (QP)^n Q` and `tr (PQ)ⁿ = tr (QP)ⁿ`;
* `Rqc.trace_mul_herm_real`, `Rqc.trace_mul_eq_ofReal`: the trace of a product of two Hermitian matrices is
  real (the two orientations of the same fact); `Rqc.trace_eq_ofReal`: the trace of a Hermitian matrix is real;
* `Rqc.re_trace_mul_nonneg`: `0 ≤ re tr (P Q)` for positive semidefinite `P, Q`.
-/

open Matrix

namespace Rqc

variable {d : ℕ}

theorem mul_pow_succ_eq (P Q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : (P * Q) ^ (n + 1) = P * (Q * P) ^ n * Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

theorem trace_pow_mul_comm (P Q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : ((P * Q) ^ n).trace = ((Q * P) ^ n).trace := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_pow_succ_eq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-- the trace of a product of two Hermitian matrices is real -/
theorem trace_mul_herm_real {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp h)

/-- the trace of a product of two Hermitian matrices is real -/
theorem trace_mul_eq_ofReal {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (P * Q).trace = (((P * Q).trace.re : ℝ) : ℂ) := by
  have h : (starRingEnd ℂ) (P * Q).trace = (P * Q).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, hQ.eq,
      Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.1 h).symm

theorem trace_eq_ofReal {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) : P.trace = ((P.trace.re : ℝ) : ℂ) := by
  simpa using trace_mul_eq_ofReal hP Matrix.isHermitian_one

section PsdTrace

open scoped ComplexOrder MatrixOrder

/-- `re tr(P Q) ≥ 0` for `P, Q ⪰ 0` -/
theorem re_trace_mul_nonneg {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hQ)
  have h := (hP.mul_mul_conjTranspose_same y).trace_nonneg
  have e : (P * (star y * y)).trace = (y * P * yᴴ).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

end PsdTrace

end Rqc
