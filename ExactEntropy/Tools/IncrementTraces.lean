import RqcLean.Haar.Twirl2Real

/-!
# Real traces of the random-walk increment

Let `C` be Hermitian with `tr C = 0` and `C′ = U C U†` (`Rqc.cj U C`) for a Haar unitary `U`.  The real traces
`reTrCp Y C U = re tr(Y C′)`, `reTrCpCp P Q C U = re tr(P C′ Q C′)` and `reTrCpSq Γ C U = re tr(Γ C′²)` are the
quantities of the second-order expansion of the entropy increment of the walk.  This file collects their means
under Haar measure (`int_reTrCp_zero`, `int_reTrCp_mul`, `int_reTrCp_sq`, `int_reTrCpCp_mul`, `int_reTrCpCp_sq`,
`int_reTrCpSq`; corollaries of the degree-one and degree-two twirls of `RqcLean.Haar.Twirl2Real`), their continuity
and pathwise signs (`reTrCpCp_nonneg`, `reTrCpSq_nonneg`), and the complex form `int_cj_PCQC` of
`E tr(P C′ Q C′)`.
-/

open MeasureTheory Matrix Rqc

noncomputable section

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-- `E tr(PC′QC′) = tr C² (d tr P tr Q − tr PQ)/(d(d²−1))` for `tr C = 0`. -/
theorem int_cj_PCQC (P Q C : 𝕄) (hd : 2 ≤ d) (hC0 : C.trace = 0) :
    ∫ U : UG d, (P * cj U C * Q * cj U C).trace ∂haarU
      = (C * C).trace * (d * P.trace * Q.trace - (P * Q).trace) / (d * (d ^ 2 - 1)) := by
  rw [integral_trace_cj_XPYQ P Q C C hd, hC0]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-! ## Real traces of the entropy increment -/

/-- `reTrCp Y C U = re tr(Y C′)`, `C′ = U C U†` -/
def reTrCp (Y C : 𝕄) (U : UG d) : ℝ := (Y * cj U C).trace.re

/-- `reTrCpCp P Q C U = re tr(P C′ Q C′)` -/
def reTrCpCp (P Q C : 𝕄) (U : UG d) : ℝ := (P * cj U C * Q * cj U C).trace.re

/-- `reTrCpSq Γ C U = re tr(Γ C′²)` -/
def reTrCpSq (Γ C : 𝕄) (U : UG d) : ℝ := (Γ * cj U C * cj U C).trace.re

theorem continuous_reTrCp (Y C : 𝕄) : Continuous (reTrCp (d := d) Y C) :=
  continuous_re_trace_of_continuous _ (continuous_const.matrix_mul (continuous_cj C))

theorem continuous_reTrCpCp (P Q C : 𝕄) : Continuous (reTrCpCp (d := d) P Q C) :=
  continuous_re_trace_of_continuous _ (((continuous_const.matrix_mul (continuous_cj C)).matrix_mul
    continuous_const).matrix_mul (continuous_cj C))

theorem continuous_reTrCpSq (Γ C : 𝕄) : Continuous (reTrCpSq (d := d) Γ C) :=
  continuous_re_trace_of_continuous _
    ((continuous_const.matrix_mul (continuous_cj C)).matrix_mul (continuous_cj C))

/-- `E re tr(A C′) = 0` for `tr C = 0` -/
theorem int_reTrCp_zero (A C : 𝕄) (hd : 0 < d) (hC0 : C.trace = 0) :
    ∫ U, reTrCp A C U ∂haarU = 0 := by
  unfold reTrCp
  rw [integral_re_haarU (continuous_const.matrix_mul (continuous_cj C)).matrix_trace,
    integral_trace_mul_cj A C hd, hC0]
  simp

/-- `E re tr(PC′) · re tr(QC′) = (re tr C²/(d²−1)) (re tr PQ − re tr P re tr Q/d)` for Hermitian `P, Q, C` with
`tr C = 0` (polarised). -/
theorem int_reTrCp_mul (P Q C : 𝕄) (hd : 2 ≤ d) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hC : C.IsHermitian) (hC0 : C.trace = 0) :
    ∫ U, reTrCp P C U * reTrCp Q C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * ((P * Q).trace.re - P.trace.re * Q.trace.re / d) := by
  have h := integral_cj_comp (fun M : 𝕄 => (P * M).trace.re * (Q * M).trace.re) C
  have h' := integral_re_trace_conj_mul P Q C C hP hQ hC hC hd
  show ∫ U : UG d, (P * cj U C).trace.re * (Q * cj U C).trace.re ∂haarU = _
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
  have hc : Continuous fun U : UG d => (P * cj U C * Q * cj U C).trace :=
    (((continuous_const.matrix_mul (continuous_cj C)).matrix_mul continuous_const).matrix_mul
      (continuous_cj C)).matrix_trace
  unfold reTrCpCp
  rw [integral_re_haarU hc, int_cj_PCQC P Q C hd hC0]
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
  have hc : Continuous fun U : UG d => (Γ * cj U (C * C)).trace :=
    (continuous_const.matrix_mul (continuous_cj _)).matrix_trace
  have hpt : ∀ U : UG d, reTrCpSq Γ C U = (Γ * cj U (C * C)).trace.re := by
    intro U; unfold reTrCpSq; rw [Matrix.mul_assoc, cj_mul]
  simp_rw [hpt]
  rw [integral_re_haarU hc, integral_trace_mul_cj Γ (C * C) hd]

theorem herm_shift (Γ : 𝕄) (hΓ : Γ.IsHermitian) (c : ℝ) :
    (Γ - ((c : ℝ) : ℂ) • (1 : 𝕄)).IsHermitian := by
  refine hΓ.sub ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

/-! ## Pathwise nonnegativity -/

open scoped ComplexOrder in
theorem trace_mul_conjTranspose_re_nonneg (X : 𝕄) : 0 ≤ (X * Xᴴ).trace.re := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

theorem reTrCpCp_nonneg (M C : 𝕄) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ reTrCpCp (Mᴴ * M) (Mᴴ * M) C U := by
  have hH := isHermitian_cj hC U
  unfold reTrCpCp
  generalize cj U C = C' at hH ⊢
  set Z : 𝕄 := M * C' * Mᴴ with hZ
  have hZh : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have : (Mᴴ * M * C' * (Mᴴ * M) * C').trace = (Z * Z).trace := by
    calc (Mᴴ * M * C' * (Mᴴ * M) * C').trace
        = (Mᴴ * (M * C' * (Mᴴ * M) * C')).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * C' * (Mᴴ * M) * C') * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Z).trace := by simp only [hZ, Matrix.mul_assoc]
  rw [this]
  exact trace_herm_sq_re_nonneg Z hZh

theorem reTrCpSq_nonneg (M C : 𝕄) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ reTrCpSq (Mᴴ * M) C U := by
  have hH := isHermitian_cj hC U
  unfold reTrCpSq
  generalize cj U C = C' at hH ⊢
  have : (Mᴴ * M * C' * C').trace = ((M * C') * (M * C')ᴴ).trace := by
    calc (Mᴴ * M * C' * C').trace
        = (Mᴴ * (M * C' * C')).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * C' * C') * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        rw [Matrix.conjTranspose_mul, hH.eq]
        simp only [Matrix.mul_assoc]
  rw [this]
  exact trace_mul_conjTranspose_re_nonneg _
