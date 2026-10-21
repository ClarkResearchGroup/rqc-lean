import RqcLean.Haar.Twirl2
import RqcLean.Matrix.Basic

/-!
# Real and Hermitian forms of the degree-one and degree-two twirl

Everything here is a corollary of the master statements of `RqcLean.Haar.Twirl2` (`integral_trace_conj`,
`integral_trace_XPYQ`, `integral_trace_mul_trace`), obtained by taking real parts and, for the last statement, by
exchanging the two conjugation conventions (`U† X U` versus `cj U X = U X U†`, `integral_cj_comp`).

* `U† X U` convention: `integral_re_trace_conj` (`E re tr(A U†XU) = re (tr A tr X/d)`),
  `integral_re_trace_conj_mul` (polarised second moment of two Hermitian traces),
  `integral_re_trace_conj_sq`;
* `U X U†` convention: `integral_trace_conj_sq_real` (the form `E (re tr(Φ Q H Q†))²`);
* `isHermitian_star_mul_mul`, `trace_herm_sq_re_nonneg`: Hermiticity of `U† X U` and `0 ≤ re tr(Z²)` for Hermitian
  `Z`.
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem sq_sub_one_ne_zero_real (hd : 2 ≤ d) : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- the product of the real parts of two real numbers written as complex numbers is the real part of the
product -/
theorem re_mul_re_of_ofReal {z w : ℂ} (hz : ((z.re : ℝ) : ℂ) = z) (hw : ((w.re : ℝ) : ℂ) = w) :
    z.re * w.re = (z * w).re := by
  conv_rhs => rw [← hz, ← hw]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- `U†XU` is Hermitian for Hermitian `X` -/
theorem isHermitian_star_mul_mul {X : 𝕄} (hX : X.IsHermitian) (U : UG d) :
    (star (U : 𝕄) * X * (U : 𝕄)).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

/-! ## Real parts in the `U† X U` convention -/

/-- `E re tr(A U†XU) = re (tr A · tr X / d)` -/
theorem integral_re_trace_conj (A X : 𝕄) (hd : 0 < d) :
    ∫ U : UG d, (A * (star (U : 𝕄) * X * (U : 𝕄))).trace.re ∂haarU = (A.trace * X.trace / d).re := by
  rw [integral_re_haarU (continuous_const.matrix_mul (continuous_V X)).matrix_trace,
    integral_trace_conj A X hd]

/-- **Real polarised second moment.** For Hermitian `X, Y, P, Q` and `d ≥ 2`,
`E re tr(X U†PU) · re tr(Y U†QU) = ((d trP trQ − tr PQ) trX trY + (d tr PQ − trP trQ) tr XY)/(d(d²−1))`
(all traces real). -/
theorem integral_re_trace_conj_mul (X Y P Q : 𝕄) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * (star (U : 𝕄) * P * (U : 𝕄))).trace.re
        * (Y * (star (U : 𝕄) * Q * (U : 𝕄))).trace.re ∂haarU
      = (((d : ℝ) * (P.trace.re * Q.trace.re) - (P * Q).trace.re) * (X.trace.re * Y.trace.re)
          + ((d : ℝ) * (P * Q).trace.re - P.trace.re * Q.trace.re) * (X * Y).trace.re)
        / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have hpt : ∀ U : UG d, (X * (star (U : 𝕄) * P * (U : 𝕄))).trace.re
        * (Y * (star (U : 𝕄) * Q * (U : 𝕄))).trace.re
      = ((X * (star (U : 𝕄) * P * (U : 𝕄))).trace * (Y * (star (U : 𝕄) * Q * (U : 𝕄))).trace).re :=
    fun U => re_mul_re_of_ofReal (trace_mul_herm_real X _ hX (isHermitian_star_mul_mul hP U))
      (trace_mul_herm_real Y _ hY (isHermitian_star_mul_mul hQ U))
  simp_rw [hpt]
  have hc : Continuous fun U : UG d => (X * (star (U : 𝕄) * P * (U : 𝕄))).trace
      * (Y * (star (U : 𝕄) * Q * (U : 𝕄))).trace :=
    ((continuous_const.matrix_mul (continuous_V P)).matrix_trace).mul
      ((continuous_const.matrix_mul (continuous_V Q)).matrix_trace)
  rw [integral_re_haarU hc, integral_trace_mul_trace X Y P Q hd]
  have key : ∀ a b c e f g : ℝ,
      ((((d : ℂ) * ((a : ℂ) * b) - e) * ((c : ℂ) * f) + ((d : ℂ) * e - (a : ℂ) * b) * g)
        / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))).re
      = (((d : ℝ) * (a * b) - e) * (c * f) + ((d : ℝ) * e - a * b) * g) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
    intro a b c e f g
    have : ((((d : ℂ) * ((a : ℂ) * b) - e) * ((c : ℂ) * f) + ((d : ℂ) * e - (a : ℂ) * b) * g)
        / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))
        = (((((d : ℝ) * (a * b) - e) * (c * f) + ((d : ℝ) * e - a * b) * g)
          / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have h := key P.trace.re Q.trace.re X.trace.re (P * Q).trace.re Y.trace.re (X * Y).trace.re
  rw [(trace_eq_ofReal hP).symm, (trace_eq_ofReal hQ).symm, (trace_eq_ofReal hX).symm,
    (trace_eq_ofReal hY).symm, (trace_mul_eq_ofReal hP hQ).symm, (trace_mul_eq_ofReal hX hY).symm] at h
  exact h

/-- `E (re tr(A U†XU))² = x_A (re tr X)² + y_A re tr X²` for Hermitian `A, X` (Weingarten coefficients of `A`) -/
theorem integral_re_trace_conj_sq (A X : 𝕄) (hA : A.IsHermitian) (hX : X.IsHermitian) (hd : 2 ≤ d) :
    ∫ U : UG d, ((A * (star (U : 𝕄) * X * (U : 𝕄))).trace.re) ^ 2 ∂haarU
      = (((d : ℝ) * A.trace.re ^ 2 - (A * A).trace.re) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) * X.trace.re ^ 2
        + (((d : ℝ) * (A * A).trace.re - A.trace.re ^ 2) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))
          * (X * X).trace.re := by
  simp_rw [sq]
  rw [integral_re_trace_conj_mul A A X X hA hA hX hX hd]
  have h1 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  have h2 := sq_sub_one_ne_zero_real hd
  field_simp
  ring

/-- `E (re tr(Φ Q H Q†))² = tr Φ² (tr H² − (tr H)²/d)/(d²−1)` for Hermitian `Φ, H` with `tr Φ = 0`. -/
theorem integral_trace_conj_sq_real (Φ H : 𝕄) (hΦ : Φ.IsHermitian) (hH : H.IsHermitian)
    (h0 : Φ.trace = 0) (hd : 2 ≤ d) :
    ∫ Q : UG d, ((Φ * cj Q H).trace.re) ^ 2 ∂haarU
      = (Φ * Φ).trace.re * ((H * H).trace.re - H.trace.re ^ 2 / d) / ((d : ℝ) ^ 2 - 1) := by
  have h := integral_cj_comp (fun M : 𝕄 => ((Φ * M).trace.re) ^ 2) H
  have h' := integral_re_trace_conj_sq Φ H hΦ hH hd
  rw [h, h', h0, Complex.zero_re]
  have h1 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  have h2 := sq_sub_one_ne_zero_real hd
  field_simp
  ring

open scoped ComplexOrder in
theorem trace_herm_sq_re_nonneg (Z : 𝕄) (hZ : Z.IsHermitian) : 0 ≤ (Z * Z).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hZ.eq] at h
  exact (Complex.nonneg_iff.mp h).1

end Rqc
