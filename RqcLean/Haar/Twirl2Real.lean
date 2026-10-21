import RqcLean.Haar.Twirl2
import RqcLean.Matrix.Basic

/-!
# Real and Hermitian forms of the degree-one and degree-two twirl

Everything here is a corollary of the master statements of `RqcLean.Haar.Twirl2` (`integral_trace_conj`,
`integral_trace_XPYQ`, `integral_trace_mul_trace`), obtained by taking real parts and by exchanging the two
conjugation conventions (`U† X U` versus `cp C U = U C U†`, `integral_cp_comp`).

* `U† X U` convention: `integral_re_trace_conj` (`E re tr(A U†XU) = re (tr A tr X/d)`),
  `integral_re_trace_conj_mul` (polarised second moment of two Hermitian traces),
  `integral_re_trace_conj_sq`, and `integral_trace_conj_sq_real` (the form `E (re tr(Φ Q H Q†))²`);
* `U C U†` convention (`cp C U`), complex forms: `int_cp_lin`, `int_cp_AVAV`, `int_cp_prod`, `int_cp_PCQC`;
* the real traces `reTrCp P C = re tr(P C′)`, `reTrCpCp P Q C = re tr(P C′ Q C′)`, `reTrCpSq Γ C = re tr(Γ C′²)`
  of the entropy increment (`C′ = U C U†`, `C` Hermitian traceless) with their means `int_reTrCp_zero`,
  `int_reTrCp_mul`/`int_reTrCp_sq`, `int_reTrCpCp_mul`/`int_reTrCpCp_sq`, `int_reTrCpSq`, and their
  pathwise sign facts.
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

/-! ## The two conjugation conventions -/

/-- The conventions `U† X U` and `cp C U = U C U†` are exchanged by `U ↦ U⁻¹`: any Haar integral of a function
of `cp C U` equals the same integral with `U† C U`. -/
theorem integral_cp_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : 𝕄 → E) (C : 𝕄) :
    ∫ U : UG d, F (cp C U) ∂haarU = ∫ U : UG d, F (star (U : 𝕄) * C * (U : 𝕄)) ∂haarU := by
  rw [← integral_inv_eq_self (fun U : UG d => F (star (U : 𝕄) * C * (U : 𝕄)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show F (cp C U) = F (star ((U⁻¹ : UG d) : 𝕄) * C * ((U⁻¹ : UG d) : 𝕄))
  simp only [UnitaryGroup.inv_apply, star_star, cp]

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
    ∫ Q : UG d, ((Φ * ((Q : 𝕄) * H * star (Q : 𝕄))).trace.re) ^ 2 ∂haarU
      = (Φ * Φ).trace.re * ((H * H).trace.re - H.trace.re ^ 2 / d) / ((d : ℝ) ^ 2 - 1) := by
  have h := integral_cp_comp (fun M : 𝕄 => ((Φ * M).trace.re) ^ 2) H
  have h' := integral_re_trace_conj_sq Φ H hΦ hH hd
  simp only [cp] at h
  rw [h, h', h0, Complex.zero_re]
  have h1 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  have h2 := sq_sub_one_ne_zero_real hd
  field_simp
  ring

/-! ## The `U C U†` convention (`cp C U`): complex forms -/

theorem int_cp_lin (A X : 𝕄) (hd : 0 < d) :
    ∫ U : UG d, (A * cp X U).trace ∂haarU = A.trace * X.trace / d := by
  rw [integral_cp_comp (fun M : 𝕄 => (A * M).trace) X]
  exact integral_trace_conj A X hd

theorem int_cp_AVAV (Γ C : 𝕄) (hd : 2 ≤ d) :
    ∫ U : UG d, (Γ * cp C U * Γ * cp C U).trace ∂haarU
      = ((d * Γ.trace ^ 2 - (Γ * Γ).trace) / (d * (d ^ 2 - 1))) * (C * C).trace
        + ((d * (Γ * Γ).trace - Γ.trace ^ 2) / (d * (d ^ 2 - 1))) * C.trace ^ 2 := by
  rw [integral_cp_comp (fun M : 𝕄 => (Γ * M * Γ * M).trace) C]
  exact integral_trace_conj_AVAV Γ C hd

/-- `E tr(PC′) tr(QC′) = tr C² (d tr PQ − tr P tr Q)/(d(d²−1))` for `tr C = 0`. -/
theorem int_cp_prod (P Q C : 𝕄) (hd : 2 ≤ d) (hC0 : C.trace = 0) :
    ∫ U : UG d, (P * cp C U).trace * (Q * cp C U).trace ∂haarU
      = (C * C).trace * (d * (P * Q).trace - P.trace * Q.trace) / (d * (d ^ 2 - 1)) := by
  rw [integral_cp_comp (fun M : 𝕄 => (P * M).trace * (Q * M).trace) C,
    integral_trace_mul_trace P Q C C hd, hC0]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-- `E tr(PC′QC′) = tr C² (d tr P tr Q − tr PQ)/(d(d²−1))` for `tr C = 0`. -/
theorem int_cp_PCQC (P Q C : 𝕄) (hd : 2 ≤ d) (hC0 : C.trace = 0) :
    ∫ U : UG d, (P * cp C U * Q * cp C U).trace ∂haarU
      = (C * C).trace * (d * P.trace * Q.trace - (P * Q).trace) / (d * (d ^ 2 - 1)) := by
  rw [integral_cp_comp (fun M : 𝕄 => (P * M * Q * M).trace) C,
    integral_trace_XPYQ P Q C C hd, hC0]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-! ## Real traces of the entropy increment -/

/-- `reTrCp Y C U = re tr(Y C′)`, `C′ = U C U†` -/
def reTrCp (Y C : 𝕄) (U : UG d) : ℝ := (Y * cp C U).trace.re

/-- `reTrCpCp P Q C U = re tr(P C′ Q C′)` -/
def reTrCpCp (P Q C : 𝕄) (U : UG d) : ℝ := (P * cp C U * Q * cp C U).trace.re

/-- `reTrCpSq Γ C U = re tr(Γ C′²)` -/
def reTrCpSq (Γ C : 𝕄) (U : UG d) : ℝ := (Γ * cp C U * cp C U).trace.re

theorem continuous_reTrCp (Y C : 𝕄) : Continuous (reTrCp (d := d) Y C) :=
  continuous_re_trace_of_continuous _ (continuous_const.matrix_mul (continuous_cp C))

theorem continuous_reTrCpCp (P Q C : 𝕄) : Continuous (reTrCpCp (d := d) P Q C) :=
  continuous_re_trace_of_continuous _ (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
    continuous_const).matrix_mul (continuous_cp C))

theorem continuous_reTrCpSq (Γ C : 𝕄) : Continuous (reTrCpSq (d := d) Γ C) :=
  continuous_re_trace_of_continuous _
    ((continuous_const.matrix_mul (continuous_cp C)).matrix_mul (continuous_cp C))

theorem reTrCp_add (P Q C : 𝕄) (U : UG d) : reTrCp (P + Q) C U = reTrCp P C U + reTrCp Q C U := by
  unfold reTrCp; rw [Matrix.add_mul, trace_add, Complex.add_re]

/-- `E re tr(A C′) = 0` for `tr C = 0` -/
theorem int_reTrCp_zero (A C : 𝕄) (hd : 0 < d) (hC0 : C.trace = 0) :
    ∫ U, reTrCp A C U ∂haarU = 0 := by
  unfold reTrCp
  rw [integral_re_haarU (continuous_const.matrix_mul (continuous_cp C)).matrix_trace,
    int_cp_lin A C hd, hC0]
  simp

/-- `E re tr(PC′) · re tr(QC′) = (re tr C²/(d²−1)) (re tr PQ − re tr P re tr Q/d)` for Hermitian `P, Q, C` with
`tr C = 0` (polarised). -/
theorem int_reTrCp_mul (P Q C : 𝕄) (hd : 2 ≤ d) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hC : C.IsHermitian) (hC0 : C.trace = 0) :
    ∫ U, reTrCp P C U * reTrCp Q C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * ((P * Q).trace.re - P.trace.re * Q.trace.re / d) := by
  have h := integral_cp_comp (fun M : 𝕄 => (P * M).trace.re * (Q * M).trace.re) C
  have h' := integral_re_trace_conj_mul P Q C C hP hQ hC hC hd
  show ∫ U : UG d, (P * cp C U).trace.re * (Q * cp C U).trace.re ∂haarU = _
  rw [h, h', hC0, Complex.zero_re]
  have h1 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  have h2 := sq_sub_one_ne_zero_real hd
  field_simp
  ring

/-- `E (re tr(PC′))² = (re tr C²/(d²−1)) (re tr P² − (re tr P)²/d)` -/
theorem int_reTrCp_sq (P C : 𝕄) (hd : 2 ≤ d) (hP : P.IsHermitian) (hC : C.IsHermitian)
    (hC0 : C.trace = 0) :
    ∫ U, reTrCp P C U ^ 2 ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * ((P * P).trace.re - P.trace.re ^ 2 / d) := by
  simp_rw [sq]
  rw [int_reTrCp_mul P P C hd hP hP hC hC0]
  ring

/-- `E re tr(PC′QC′) = (re tr C²/(d²−1)) (re tr P re tr Q − re tr PQ/d)` for Hermitian `P, Q, C`, `tr C = 0`. -/
theorem int_reTrCpCp_mul (P Q C : 𝕄) (hd : 2 ≤ d) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hC : C.IsHermitian) (hC0 : C.trace = 0) :
    ∫ U, reTrCpCp P Q C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (P.trace.re * Q.trace.re - (P * Q).trace.re / d) := by
  have hc : Continuous fun U : UG d => (P * cp C U * Q * cp C U).trace :=
    (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul continuous_const).matrix_mul
      (continuous_cp C)).matrix_trace
  unfold reTrCpCp
  rw [integral_re_haarU hc, int_cp_PCQC P Q C hd hC0]
  have key : ∀ a b c e : ℝ,
      (((c : ℂ) * ((d : ℂ) * a * b - e) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))).re
      = c / ((d : ℝ) ^ 2 - 1) * (a * b - e / d) := by
    intro a b c e
    have h1 : (d : ℝ) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      exact this.ne'
    have h2 := sq_sub_one_ne_zero_real hd
    have : (((c : ℂ) * ((d : ℂ) * a * b - e) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))))
        = ((c / ((d : ℝ) ^ 2 - 1) * (a * b - e / d) : ℝ) : ℂ) := by
      have h1' : (d : ℂ) ≠ 0 := by exact_mod_cast h1
      have h2' : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast h2
      push_cast
      field_simp
    rw [this, Complex.ofReal_re]
  have h := key P.trace.re Q.trace.re (C * C).trace.re (P * Q).trace.re
  rw [(trace_eq_ofReal hP).symm, (trace_eq_ofReal hQ).symm, (trace_mul_eq_ofReal hC hC).symm,
    (trace_mul_eq_ofReal hP hQ).symm] at h
  exact h

/-- `E re tr(AC′AC′) = (re tr C²/(d²−1)) ((re tr A)² − re tr A²/d)` -/
theorem int_reTrCpCp_sq (A C : 𝕄) (hd : 2 ≤ d) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hC0 : C.trace = 0) :
    ∫ U, reTrCpCp A A C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (A.trace.re ^ 2 - (A * A).trace.re / d) := by
  rw [int_reTrCpCp_mul A A C hd hA hA hC hC0]
  ring

/-- `E re tr(Γ C′²) = re (tr Γ tr C²/d)` -/
theorem int_reTrCpSq (Γ C : 𝕄) (hd : 0 < d) :
    ∫ U, reTrCpSq Γ C U ∂haarU = (Γ.trace * (C * C).trace / d).re := by
  have hc : Continuous fun U : UG d => (Γ * cp (C * C) U).trace :=
    (continuous_const.matrix_mul (continuous_cp _)).matrix_trace
  have hpt : ∀ U : UG d, reTrCpSq Γ C U = (Γ * cp (C * C) U).trace.re := by
    intro U; simp only [reTrCpSq, Matrix.mul_assoc, cp_mul_cp]
  simp_rw [hpt]
  rw [integral_re_haarU hc, int_cp_lin Γ (C * C) hd]

theorem herm_shift (Γ : 𝕄) (hΓ : Γ.IsHermitian) (c : ℝ) :
    (Γ - ((c : ℝ) : ℂ) • (1 : 𝕄)).IsHermitian := by
  refine hΓ.sub ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-! ## Pathwise nonnegativity -/

open scoped ComplexOrder in
theorem trace_herm_sq_re_nonneg (Z : 𝕄) (hZ : Z.IsHermitian) : 0 ≤ (Z * Z).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hZ.eq] at h
  exact (Complex.nonneg_iff.mp h).1

open scoped ComplexOrder in
theorem trace_mul_conjTranspose_re_nonneg (X : 𝕄) : 0 ≤ (X * Xᴴ).trace.re := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

theorem reTrCpCp_nonneg (M C : 𝕄) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ reTrCpCp (Mᴴ * M) (Mᴴ * M) C U := by
  have hH := cp_herm hC U
  set Z : 𝕄 := M * cp C U * Mᴴ with hZ
  have hZh : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have : (Mᴴ * M * cp C U * (Mᴴ * M) * cp C U).trace = (Z * Z).trace := by
    calc (Mᴴ * M * cp C U * (Mᴴ * M) * cp C U).trace
        = (Mᴴ * (M * cp C U * (Mᴴ * M) * cp C U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * cp C U * (Mᴴ * M) * cp C U) * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Z).trace := by simp only [hZ, Matrix.mul_assoc]
  unfold reTrCpCp
  rw [this]
  exact trace_herm_sq_re_nonneg Z hZh

theorem reTrCpSq_nonneg (M C : 𝕄) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ reTrCpSq (Mᴴ * M) C U := by
  have hH := cp_herm hC U
  have : (Mᴴ * M * cp C U * cp C U).trace = ((M * cp C U) * (M * cp C U)ᴴ).trace := by
    calc (Mᴴ * M * cp C U * cp C U).trace
        = (Mᴴ * (M * cp C U * cp C U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * cp C U * cp C U) * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        rw [Matrix.conjTranspose_mul, hH.eq]
        simp only [Matrix.mul_assoc]
  unfold reTrCpSq
  rw [this]
  exact trace_mul_conjTranspose_re_nonneg _

end Rqc
