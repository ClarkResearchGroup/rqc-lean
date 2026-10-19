import ExactEntropy.Walk.GramSchmidt
import Mathlib.LinearAlgebra.Matrix.Hermitian

open MeasureTheory Matrix

namespace PoincareProof

open HaarTwirl

/-- the trace of a product of two Hermitian matrices is real -/
theorem trace_mul_herm_real {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp h)

theorem integral_trace_conj_sq_real {d : ℕ} (Φ H : Matrix (Fin d) (Fin d) ℂ)
    (hΦ : Φ.IsHermitian) (hH : H.IsHermitian)
    (h0 : Φ.trace = 0) (hd : 2 ≤ d) :
    ∫ Q : UG d, ((Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H * star (Q : Matrix (Fin d) (Fin d) ℂ))).trace.re) ^ 2
        ∂haarU
      = (Φ * Φ).trace.re * ((H * H).trace.re - H.trace.re ^ 2 / d) / ((d : ℝ) ^ 2 - 1) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
    have : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    linarith
  have h := integral_trace_conj_sq Φ H hd
  rw [← integral_inv_eq_self (fun U : UG d => (Φ * (star (U : Matrix (Fin d) (Fin d) ℂ) * H *
    (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2)] at h
  simp only [UnitaryGroup.inv_apply, star_star] at h
  have hpt : ∀ Q : UG d, (((Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H *
      star (Q : Matrix (Fin d) (Fin d) ℂ))).trace.re ^ 2 : ℝ) : ℂ)
      = (Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H * star (Q : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 := by
    intro Q
    have hM : ((Q : Matrix (Fin d) (Fin d) ℂ) * H * star (Q : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH.eq, Matrix.mul_assoc]
    rw [Complex.ofReal_pow, trace_mul_herm_real _ _ hΦ hM]
  have hre : (((∫ Q : UG d, ((Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H *
      star (Q : Matrix (Fin d) (Fin d) ℂ))).trace.re) ^ 2 ∂haarU : ℝ)) : ℂ)
      = ∫ Q : UG d, (Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H *
      star (Q : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 ∂haarU := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
  rw [h] at hre
  have hΦr := trace_mul_herm_real Φ Φ hΦ hΦ
  have hHr := trace_mul_herm_real H H hH hH
  have hHt : (((H.trace.re : ℝ)) : ℂ) = H.trace := by
    have := trace_mul_herm_real H 1 hH Matrix.isHermitian_one
    simpa using this
  apply Complex.ofReal_injective
  rw [hre, h0]
  push_cast
  rw [hΦr, hHr, hHt]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have h2 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hd2
  field_simp
  ring

end PoincareProof

