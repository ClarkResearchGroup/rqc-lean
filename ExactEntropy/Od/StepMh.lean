import ExactEntropy.Od.Normalised
import ExactEntropy.Od.Scalar
import RqcLean.Matrix.SpecSum
import RqcLean.Matrix.Basic
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Klein
import RqcLean.Matrix.SqrtResolvent
import RqcLean.Spectral.PowerSums

/-!
# Lemma Mh (α = ½) and the moment bound `E m̃_{1/2}(ρ_t)` (od plan, row `StepMh`; od_note Lemma Mh, (c))

* twirl glue: `int_cp_sq`, `int_cp_prod` (`E tr(PC′)tr(QC′)`), `int_cp_PCQC` (`E tr(PC′QC′)`),
  all with `tr C = 0`;
* `int_mhn_frame_le` : for `ρ = MMᴴ ≻ 0`,
  `∫ m̃_{1/2}(M(1+C′)Mᴴ) ≤ m̃_{1/2}(ρ)(1 + γκ/d) − c₁ κ μ_{1/2}(x)`, `x = d·normEig ρ`
  (`γ = gammaH ε d`, `c₁ = c1H ε d`);
* `P1_mhn_le` : `P1 B mhn Y ≤ mhn Y (1 + γκ/d) − (c₁κ/4) mhn Y ³` (with `nash_half`);
* `Emhn_le_abs` : along the walk, `E mhn(X_t) ≤ λᵗ/√(1 + 2ht/λ)`, `λ = 1+γκ/d`, `h = c₁κ/4`
  (Jensen for the cube + `ode_step`);
* `Emhn_le` : in the `Setting.stepC` conventions (`tr BᴴB = d`, `d ≥ 16`, `ε ≤ 1/33`),
  `E mhn(X_t) ≤ exp(0.4268 τ/d)/√(1 + 0.05602 τ)`, `τ = κ t`.
-/

open Rqc.SqrtResolvent
open MeasureTheory Matrix Rqc
open scoped ComplexOrder

noncomputable section

namespace Od

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

open Route2

/-! ## Twirl glue (`tr C = 0`) -/

theorem int_cp_sq (A C : Mat) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * cp C U).trace ^ 2 ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * C.trace ^ 2
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * (C * C).trace := by
  have h := integral_trace_conj_sq A C hd
  rw [← integral_inv_eq_self (fun U : UG d => (A * (star (U : Mat) * C * (U : Mat))).trace ^ 2)] at h
  simpa [UnitaryGroup.inv_apply, star_star, cp] using h

theorem continuous_trace_cp (A C : Mat) : Continuous fun U : UG d => (A * cp C U).trace :=
  (continuous_const.matrix_mul (continuous_cp C)).matrix_trace

theorem continuous_trace_PCQC (P Q C : Mat) :
    Continuous fun U : UG d => (P * cp C U * Q * cp C U).trace :=
  (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul continuous_const).matrix_mul
    (continuous_cp C)).matrix_trace

/-- `E tr(PC′) tr(QC′) = tr C² (d tr PQ − tr P tr Q)/(d(d²−1))` (`tr C = 0`). -/
theorem int_cp_prod (P Q C : Mat) (hd : 2 ≤ d) (hC0 : C.trace = 0) :
    ∫ U : UG d, (P * cp C U).trace * (Q * cp C U).trace ∂haarU
      = (C * C).trace * (d * (P * Q).trace - P.trace * Q.trace) / (d * (d ^ 2 - 1)) := by
  have hpt : ∀ U : UG d, (P * cp C U).trace * (Q * cp C U).trace
      = (1 / 4 : ℂ) * ((P + Q) * cp C U).trace ^ 2 - (1 / 4 : ℂ) * ((P - Q) * cp C U).trace ^ 2 := by
    intro U
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub]
    ring
  simp_rw [hpt]
  have i1 : Integrable (fun U : UG d => ((P + Q) * cp C U).trace ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_trace_cp _ C).pow 2)
  have i2 : Integrable (fun U : UG d => ((P - Q) * cp C U).trace ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_trace_cp _ C).pow 2)
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, int_cp_sq _ _ hd, int_cp_sq _ _ hd, hC0]
  have hQP : (Q * P).trace = (P * Q).trace := Matrix.trace_mul_comm Q P
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, hQP]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast sq_sub_one_ne_zero_real hd
  field_simp
  ring

/-- `E tr(PC′QC′) = tr C² (d tr P tr Q − tr PQ)/(d(d²−1))` (`tr C = 0`). -/
theorem int_cp_PCQC (P Q C : Mat) (hd : 2 ≤ d) (hC0 : C.trace = 0) :
    ∫ U : UG d, (P * cp C U * Q * cp C U).trace ∂haarU
      = (C * C).trace * (d * P.trace * Q.trace - (P * Q).trace) / (d * (d ^ 2 - 1)) := by
  have hpt : ∀ U : UG d, (P * cp C U * Q * cp C U).trace
      = (1 / 4 : ℂ) * ((P + Q) * cp C U * (P + Q) * cp C U).trace
        - (1 / 4 : ℂ) * ((P - Q) * cp C U * (P - Q) * cp C U).trace := by
    intro U
    have hc : (Q * cp C U * P * cp C U).trace = (P * cp C U * Q * cp C U).trace := by
      rw [show Q * cp C U * P * cp C U = (Q * cp C U) * (P * cp C U) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add,
      Matrix.trace_sub, hc]
    ring
  simp_rw [hpt]
  have i1 : Integrable (fun U : UG d => ((P + Q) * cp C U * (P + Q) * cp C U).trace) haarU :=
    integrable_haarU_of_continuous _ (continuous_trace_PCQC _ _ C)
  have i2 : Integrable (fun U : UG d => ((P - Q) * cp C U * (P - Q) * cp C U).trace) haarU :=
    integrable_haarU_of_continuous _ (continuous_trace_PCQC _ _ C)
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, int_cp_AVAV _ _ hd, int_cp_AVAV _ _ hd, hC0]
  have hQP : (Q * P).trace = (P * Q).trace := Matrix.trace_mul_comm Q P
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, hQP]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast sq_sub_one_ne_zero_real hd
  field_simp
  ring

/-- `tr(AB)` is real for Hermitian `A, B`. -/
theorem im_trace_mul_herm {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  simp at this
  linarith

theorem trace_mul_herm_eq {A B : Mat} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (((A * B).trace.re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [im_trace_mul_herm hA hB])

/-! ## The eigenframe of `ρ = MMᴴ` -/

section Frame

/-- `W = Mᴴ V` (columns `Mᴴ vᵢ`) -/
def Wfr {M : Mat} (hρ : (M * Mᴴ).PosDef) : Mat := Mᴴ * (hρ.1.eigenvectorUnitary : Mat)

/-- `Pᵢ = W Eᵢᵢ Wᴴ` -/
def Pmr {M : Mat} (hρ : (M * Mᴴ).PosDef) (i : Fin d) : Mat := Wfr hρ * Matrix.single i i (1 : ℂ) * (Wfr hρ)ᴴ

theorem Wfr_herm_mul {M : Mat} (hρ : (M * Mᴴ).PosDef) : (Wfr hρ)ᴴ * Wfr hρ = diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) := by
  unfold Wfr
  have h := eig_self hρ.1
  have hu := eig_unitary hρ.1
  set V : Mat := (hρ.1.eigenvectorUnitary : Mat)
  rw [conjTranspose_mul, conjTranspose_conjTranspose,
    show Vᴴ * M * (Mᴴ * V) = Vᴴ * (M * Mᴴ) * V by simp only [Matrix.mul_assoc]]
  conv_lhs => rw [h]
  rw [show Vᴴ * (V * diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * Vᴴ) * V
      = (Vᴴ * V) * diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) * (Vᴴ * V) by
    simp only [Matrix.mul_assoc], hu, Matrix.one_mul, Matrix.mul_one]

theorem trace_Pmr {M : Mat} (hρ : (M * Mᴴ).PosDef) (i : Fin d) : (Pmr hρ i).trace = (hρ.1.eigenvalues i : ℂ) := by
  unfold Pmr
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Wfr_herm_mul, trace_single_mul]
  simp

theorem trace_Pmr_mul {M : Mat} (hρ : (M * Mᴴ).PosDef) (i j : Fin d) :
    (Pmr hρ i * Pmr hρ j).trace
      = if i = j then ((hρ.1.eigenvalues i ^ 2 : ℝ) : ℂ) else 0 := by
  unfold Pmr
  set W := Wfr hρ
  have e : W * Matrix.single i i (1 : ℂ) * Wᴴ * (W * Matrix.single j j 1 * Wᴴ)
      = W * (Matrix.single i i (1 : ℂ) * (Wᴴ * W) * Matrix.single j j 1 * Wᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, Wfr_herm_mul, single_mul_mul_single,
    show Matrix.single i j ((1 : ℂ) * diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) i j * 1) * Wᴴ * W
      = Matrix.single i j ((1 : ℂ) * diagonal (fun i => (hρ.1.eigenvalues i : ℂ)) i j * 1) * (Wᴴ * W) by
      simp only [Matrix.mul_assoc], Wfr_herm_mul, trace_single_mul]
  by_cases h : i = j
  · subst h; simp [sq]
  · simp [h]

/-- `‖(Wᴴ C′ W)ᵢⱼ‖² = re tr(Pᵢ C′ Pⱼ C′)` for Hermitian `C′`. -/
theorem norm_K_sq {M : Mat} (hρ : (M * Mᴴ).PosDef) {C' : Mat} (hC' : C'.IsHermitian) (i j : Fin d) :
    ‖((Wfr hρ)ᴴ * C' * Wfr hρ) i j‖ ^ 2 = (Pmr hρ i * C' * Pmr hρ j * C').trace.re := by
  unfold Pmr
  set W := Wfr hρ
  set K := Wᴴ * C' * W with hK
  have hKh : Kᴴ = K := by
    rw [hK, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hC'.eq,
      Matrix.mul_assoc]
  have e : W * Matrix.single i i (1 : ℂ) * Wᴴ * C' * (W * Matrix.single j j 1 * Wᴴ) * C'
      = W * (Matrix.single i i (1 : ℂ) * K * Matrix.single j j 1 * (Wᴴ * C')) := by
    simp only [hK, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, single_mul_mul_single,
    show Matrix.single i j ((1 : ℂ) * K i j * 1) * (Wᴴ * C') * W = Matrix.single i j ((1 : ℂ) * K i j * 1) * K by
      simp only [hK, Matrix.mul_assoc], trace_single_mul]
  have hji : K j i = star (K i j) := by
    conv_lhs => rw [← hKh]
    rfl
  rw [hji, one_mul, mul_one, smul_eq_mul]
  have := Complex.mul_conj (K i j)
  simp only [RCLike.star_def] at *
  rw [this, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end Frame

/-! ## The scalar pointwise step -/

theorem scalar_pw (S S' L Q a T s ε : ℝ) (hT : 0 < T) (hs : 0 < s) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hS : 0 ≤ S) (hL : |L| ≤ ε * S) (ha : |a| ≤ ε * T) (hQ : 0 ≤ Q)
    (hS' : S' ≤ S + L / 2 - (1 + ε)⁻¹ * Q) :
    S' / (s * √(1 + a / T)) ≤ S / s + 1 / (2 * s) * L + (-(S / (2 * T * s))) * a
      + (-(1 / (4 * T * s))) * (L * a) + betaH ε * (1 + ε / 2) * S / (T ^ 2 * s) * a ^ 2
      - 1 / ((1 + ε) * √(1 + ε) * s) * Q := by
  set ξ := a / T with hξdef
  have hξ : |ξ| ≤ ε := by
    rw [hξdef, abs_div, abs_of_pos hT, div_le_iff₀ hT]; exact ha
  have hξ1 := abs_le.mp hξ
  have h1ξ : 0 < 1 + ξ := by linarith
  have hsq : 0 < √(1 + ξ) := Real.sqrt_pos.2 h1ξ
  set r := (√(1 + ξ))⁻¹ with hrdef
  have hr0 : 0 < r := inv_pos.2 hsq
  have hβ0 : 0 ≤ betaH ε := by unfold betaH; positivity
  have hup := inv_sqrt_taylor ε ξ hε1 hξ
  rw [← hrdef] at hup
  have hsε : 0 < √(1 + ε) := Real.sqrt_pos.2 (by linarith)
  have hlo : (√(1 + ε))⁻¹ ≤ r := inv_anti₀ hsq (Real.sqrt_le_sqrt (by linarith))
  have hL1 := abs_le.mp hL
  have hSL : 0 ≤ S + L / 2 := by nlinarith
  have hξ2 : 0 ≤ ξ ^ 2 := sq_nonneg _
  have hε1' : 0 < 1 + ε := by linarith
  have e1 : S' / (s * √(1 + a / T)) = S' * r / s := by
    rw [← hξdef, hrdef]; field_simp
  have k1 : S' * r ≤ (S + L / 2) * r - (1 + ε)⁻¹ * Q * r := by
    have := mul_le_mul_of_nonneg_right hS' hr0.le; linarith
  have k2 : (S + L / 2) * r ≤ (S + L / 2) * (1 - ξ / 2 + betaH ε * ξ ^ 2) :=
    mul_le_mul_of_nonneg_left hup hSL
  have k3 : (1 + ε)⁻¹ * Q * (√(1 + ε))⁻¹ ≤ (1 + ε)⁻¹ * Q * r :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have k4 : (S + L / 2) * (betaH ε * ξ ^ 2) ≤ S * (1 + ε / 2) * (betaH ε * ξ ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
  have key : S' * r ≤ S + L / 2 - S * ξ / 2 - L * ξ / 4 + S * (1 + ε / 2) * (betaH ε * ξ ^ 2)
      - (1 + ε)⁻¹ * Q * (√(1 + ε))⁻¹ := by nlinarith
  have e2 : S / s + 1 / (2 * s) * L + (-(S / (2 * T * s))) * a
      + (-(1 / (4 * T * s))) * (L * a) + betaH ε * (1 + ε / 2) * S / (T ^ 2 * s) * a ^ 2
      - 1 / ((1 + ε) * √(1 + ε) * s) * Q
      = (S + L / 2 - S * ξ / 2 - L * ξ / 4 + S * (1 + ε / 2) * (betaH ε * ξ ^ 2)
      - (1 + ε)⁻¹ * Q * (√(1 + ε))⁻¹) / s := by
    rw [hξdef]; field_simp; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key hs.le

/-! ## Pointwise glue for `C′ = U C Uᴴ` -/

theorem cp_psd {A : Mat} (hA : A.PosSemidef) (u : UG d) : (cp A u).PosSemidef := by
  unfold cp; rw [Matrix.star_eq_conjTranspose]; exact hA.mul_mul_conjTranspose_same _

theorem cp_smul_one (ε : ℝ) (u : UG d) : cp (ε • (1 : Mat)) u = ε • (1 : Mat) := by
  unfold cp
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mem_unitaryGroup_iff.mp u.2]

theorem cp_add (A B : Mat) (u : UG d) : cp (A + B) u = cp A u + cp B u := by
  unfold cp; rw [Matrix.mul_add, Matrix.add_mul]

theorem cp_sub (A B : Mat) (u : UG d) : cp (A - B) u = cp A u - cp B u := by
  unfold cp; rw [Matrix.mul_sub, Matrix.sub_mul]

theorem abs_re_trace_le_h {P C' : Mat} {ε : ℝ} (hP : P.PosSemidef)
    (hlo : (C' + ε • (1 : Mat)).PosSemidef) (hup : (ε • (1 : Mat) - C').PosSemidef) :
    |(P * C').trace.re| ≤ ε * P.trace.re := by
  have h1 := Rqc.re_trace_mul_nonneg hP hup
  have h2 := Rqc.re_trace_mul_nonneg hP hlo
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    re_trace_smul] at h1
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Complex.add_re,
    re_trace_smul] at h2
  rw [abs_le]; constructor <;> linarith

theorem trace_herm_eq {A : Mat} (hA : A.IsHermitian) : A.trace = ((A.trace.re : ℝ) : ℂ) := by
  have h : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose, hA.eq]
  have := congrArg Complex.im h
  simp at this
  exact Complex.ext (by simp) (by simp; linarith)

/-- linearity of the integral for the six-term integrand used below -/
theorem integral_lin6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f1 f2 f3 f4 f5 : Ω → ℝ) (i1 : Integrable f1 μ) (i2 : Integrable f2 μ) (i3 : Integrable f3 μ)
    (i4 : Integrable f4 μ) (i5 : Integrable f5 μ) (c0 k1 k2 k3 k4 k5 : ℝ) :
    ∫ u, (c0 + k1 * f1 u + k2 * f2 u + k3 * f3 u + k4 * f4 u - k5 * f5 u) ∂μ
      = c0 + k1 * ∫ u, f1 u ∂μ + k2 * ∫ u, f2 u ∂μ + k3 * ∫ u, f3 u ∂μ + k4 * ∫ u, f4 u ∂μ
        - k5 * ∫ u, f5 u ∂μ := by
  have j1 : Integrable (fun u => c0 + k1 * f1 u) μ := (integrable_const _).add (i1.const_mul _)
  have j2 : Integrable (fun u => c0 + k1 * f1 u + k2 * f2 u) μ := j1.add (i2.const_mul _)
  have j3 : Integrable (fun u => c0 + k1 * f1 u + k2 * f2 u + k3 * f3 u) μ := j2.add (i3.const_mul _)
  have j4 : Integrable (fun u => c0 + k1 * f1 u + k2 * f2 u + k3 * f3 u + k4 * f4 u) μ :=
    j3.add (i4.const_mul _)
  rw [integral_sub j4 (i5.const_mul _), integral_add j3 (i4.const_mul _),
    integral_add j2 (i3.const_mul _), integral_add j1 (i2.const_mul _),
    integral_add (integrable_const _) (i1.const_mul _), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

/-! ## Lemma Mh in frame form -/

/-- the twirl of one entry: `E ‖(Wᴴ C′ W)ᵢⱼ‖² ≥ p₂(d−1)λᵢλⱼ/(d(d²−1))` -/
theorem int_normK_sq_ge {M C : Mat} (hρ : (M * Mᴴ).PosDef) (hC : C.IsHermitian)
    (hC0 : C.trace = 0) (hd : 2 ≤ d) (i j : Fin d) :
    (C * C).trace.re * ((d : ℝ) - 1) * (hρ.1.eigenvalues i * hρ.1.eigenvalues j)
        / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))
      ≤ ∫ u, ‖((Wfr hρ)ᴴ * cp C u * Wfr hρ) i j‖ ^ 2 ∂haarU := by
  set l := hρ.1.eigenvalues
  have hl : ∀ k, 0 < l k := hρ.eigenvalues_pos
  have hpt : ∀ u : UG d, ‖((Wfr hρ)ᴴ * cp C u * Wfr hρ) i j‖ ^ 2
      = (Pmr hρ i * cp C u * Pmr hρ j * cp C u).trace.re := fun u =>
    norm_K_sq hρ (cp_herm hC u) i j
  simp_rw [hpt]
  rw [integral_re_haarU (continuous_trace_PCQC _ _ C), int_cp_PCQC _ _ C hd hC0, trace_Pmr, trace_Pmr,
    trace_Pmr_mul, trace_mul_herm_eq hC hC]
  set p₂ := (C * C).trace.re
  have hp : 0 ≤ p₂ := trace_herm_sq_re_nonneg C hC
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by nlinarith
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have e : ((p₂ : ℂ) * ((d : ℂ) * (l i : ℂ) * (l i : ℂ) - ((l i ^ 2 : ℝ) : ℂ))
        / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))
        = ((p₂ * ((d : ℝ) - 1) * (l i * l i) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]; simp only [Complex.ofReal_re]; exact le_rfl
  · simp only [hij, ↓reduceIte]
    have e : ((p₂ : ℂ) * ((d : ℂ) * (l i : ℂ) * (l j : ℂ) - 0) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))
        = ((p₂ * d * (l i * l j) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]; simp only [Complex.ofReal_re]
    apply div_le_div_of_nonneg_right _ hD.le
    have := mul_pos (hl i) (hl j)
    nlinarith

/-- `μ_{1/2}(x)` for `x = d·normEig ρ`, in eigenvalues: `Σᵢⱼ √min(λᵢ,λⱼ)/(d√(d tr ρ))`. -/
theorem muhalf_eq {X : Mat} (hX : X.PosDef) (hd : 0 < d) :
    muhalf (fun i => (d : ℝ) * Rqc.normEig hX.1 i)
      = (∑ i, ∑ j, √(min (hX.1.eigenvalues i) (hX.1.eigenvalues j)))
          / ((d : ℝ) * √((d : ℝ) * X.trace.re)) := by
  set l := hX.1.eigenvalues
  have hl : ∀ k, 0 < l k := hX.eigenvalues_pos
  have hT : X.trace.re = ∑ k, l k := trace_eq_specSum hX.1
  set T := X.trace.re
  have hT0 : 0 < T := by
    rw [hT]; exact Finset.sum_pos (fun k _ => hl k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 ≤ (d : ℝ) / T := by positivity
  have e : ∀ i j, √(min ((d : ℝ) * Rqc.normEig hX.1 i) ((d : ℝ) * Rqc.normEig hX.1 j))
      = √((d : ℝ) / T) * √(min (l i) (l j)) := by
    intro i j
    unfold Rqc.normEig
    rw [← hT]
    rw [show (d : ℝ) * (l i / T) = (d / T) * l i by ring,
      show (d : ℝ) * (l j / T) = (d / T) * l j by ring, ← mul_min_of_nonneg _ _ hc,
      Real.sqrt_mul hc]
  unfold muhalf
  simp_rw [e, ← Finset.mul_sum]
  rw [Real.sqrt_div' _ hT0.le, Real.sqrt_mul hdR.le]
  have h1 : 0 < √(d : ℝ) := Real.sqrt_pos.2 hdR
  have h2 : 0 < √T := Real.sqrt_pos.2 hT0
  have hdd : (d : ℝ) = √(d : ℝ) ^ 2 := (Real.sq_sqrt hdR.le).symm
  generalize √(d : ℝ) = r at h1 hdd ⊢
  generalize √T = q at h2 ⊢
  rw [hdd]
  field_simp

theorem mhn_nonneg (X : Mat) : 0 ≤ mhn X := by
  unfold mhn Rqc.specSum
  split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simp

/-- **Lemma Mh (α = ½), frame form.** `ρ = MMᴴ ≻ 0`, `MᴴM ≻ 0`, `C` Hermitian, `−ε ⪯ C ⪯ ε`,
`tr C = 0`, `κ = d tr C²/(d²−1)`:
`∫ m̃_{1/2}(M(1+C′)Mᴴ) ≤ m̃_{1/2}(ρ)(1 + γκ/d) − c₁κ μ_{1/2}(d·normEig ρ)`. -/
theorem int_mhn_frame_le {M C : Mat} (hρ : (M * Mᴴ).PosDef) (hN : (Mᴴ * M).PosDef) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : C.IsHermitian) (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hC0 : C.trace = 0) (hd : 2 ≤ d) :
    ∫ u, mhn (M * (1 + cp C u) * Mᴴ) ∂haarU
      ≤ mhn (M * Mᴴ) * (1 + gammaH ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d)
        - c1H ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1))
          * muhalf (fun i => (d : ℝ) * Rqc.normEig hρ.1 i) := by
  set l := hρ.1.eigenvalues with hldef
  set V : Mat := (hρ.1.eigenvectorUnitary : Mat) with hVdef
  set W := Wfr hρ with hWdef
  set Ph := Phalf M hρ.1 with hPhdef
  set N := Mᴴ * M with hNdef
  set p₂ := (C * C).trace.re with hp₂def
  have hl : ∀ k, 0 < l k := hρ.eigenvalues_pos
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hD : 0 < (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by nlinarith
  have hd21 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hp : 0 ≤ p₂ := trace_herm_sq_re_nonneg C hC
  -- traces and spectral sums
  set T := (M * Mᴴ).trace.re with hTdef
  have hTl : T = ∑ k, l k := trace_eq_specSum hρ.1
  have hT : 0 < T := by
    rw [hTl]; exact Finset.sum_pos (fun k _ => hl k) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩
  set S := ∑ k, √(l k) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  set s := √((d : ℝ) * T) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hmhn : mhn (M * Mᴴ) = S / s := by
    unfold mhn; rw [Rqc.specSum_of_isHermitian hρ.1]
  have hNtr : N.trace.re = T := by rw [hNdef, hTdef, Matrix.trace_mul_comm]
  have hNpsd : N.PosSemidef := hN.posSemidef
  have hNh : N.IsHermitian := hNpsd.1
  -- the linear-term matrix `Ph`
  have hDpsd : (V * diagonal (fun i => (((√(l i))⁻¹ : ℝ) : ℂ)) * Vᴴ).PosSemidef := by
    refine PosSemidef.mul_mul_conjTranspose_same ?_ V
    rw [posSemidef_diagonal_iff]
    intro i; exact_mod_cast (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hPhpsd : Ph.PosSemidef := by
    rw [hPhdef]; unfold Phalf
    exact hDpsd.conjTranspose_mul_mul_same M
  have hPhh : Ph.IsHermitian := hPhpsd.1
  have hPhtr : Ph.trace.re = S := by
    have e : Ph.trace = ((M * Mᴴ) * (V * diagonal (fun i => (((√(l i))⁻¹ : ℝ) : ℂ)) * Vᴴ)).trace := by
      rw [hPhdef]; unfold Phalf
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rfl
    rw [e, re_trace_mul_conj_diagonal]
    have hVV : Vᴴ * (M * Mᴴ) * V = diagonal (fun i => (l i : ℂ)) := by
      have := Wfr_herm_mul hρ
      rw [← this]; unfold Wfr
      rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]; rfl
    rw [hVV]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diagonal_apply_eq, Complex.ofReal_re]
    have hsq : √(l i) * √(l i) = l i := Real.mul_self_sqrt (hl i).le
    have : 0 < √(l i) := Real.sqrt_pos.2 (hl i)
    calc l i * (√(l i))⁻¹ = √(l i) * √(l i) * (√(l i))⁻¹ := by rw [hsq]
      _ = √(l i) := by field_simp
  -- the integrand pieces
  obtain ⟨Lf, hLf⟩ : ∃ f : UG d → ℝ, f = fun u => (Ph * cp C u).trace.re := ⟨_, rfl⟩
  obtain ⟨af, haf⟩ : ∃ f : UG d → ℝ, f = fun u => (N * cp C u).trace.re := ⟨_, rfl⟩
  obtain ⟨Qf, hQf⟩ : ∃ f : UG d → ℝ,
      f = fun u => ∑ i, ∑ j, whalf (l i) (l j) * ‖(Wᴴ * cp C u * W) i j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k : ℝ, k = 1 / (2 * s) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℝ, k = -(S / (2 * T * s)) := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ k : ℝ, k = -(1 / (4 * T * s)) := ⟨_, rfl⟩
  obtain ⟨k4, hk4⟩ : ∃ k : ℝ, k = betaH ε * (1 + ε / 2) * S / (T ^ 2 * s) := ⟨_, rfl⟩
  obtain ⟨k5, hk5⟩ : ∃ k : ℝ, k = 1 / ((1 + ε) * √(1 + ε) * s) := ⟨_, rfl⟩
  -- continuity
  have cL : Continuous Lf := by rw [hLf]; exact continuous_t2 Ph C
  have ca : Continuous af := by rw [haf]; exact continuous_t2 N C
  have cQ : Continuous Qf := by
    rw [hQf]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul ((((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
      continuous_const).matrix_elem i j).norm.pow 2)
  have iL := integrable_haarU_of_continuous _ cL
  have ia := integrable_haarU_of_continuous _ ca
  have iLa := integrable_haarU_of_continuous _ (cL.mul ca)
  have ia2 : Integrable (fun u => af u ^ 2) haarU := integrable_haarU_of_continuous _ (ca.pow 2)
  have iQ := integrable_haarU_of_continuous _ cQ
  -- pointwise bound
  have hpw : ∀ u, mhn (M * (1 + cp C u) * Mᴴ) ≤ S / s + k1 * Lf u + k2 * af u
      + k3 * (Lf u * af u) + k4 * af u ^ 2 - k5 * Qf u := by
    intro u
    have hlo' : (cp C u + ε • (1 : Mat)).PosSemidef := by
      rw [← cp_smul_one ε u, ← cp_add]; exact cp_psd hlo u
    have hup' : (ε • (1 : Mat) - cp C u).PosSemidef := by
      rw [← cp_smul_one ε u, ← cp_sub]; exact cp_psd hup u
    have hR := lemmaR_half hρ hε0 hε1.le hlo' hup'
    have hQeq : ∑ i, ∑ j, whalf (hρ.1.eigenvalues i) (hρ.1.eigenvalues j) *
        (hρ.1.eigenvalues i * hρ.1.eigenvalues j) * ‖Ctil M (cp C u) hρ.1 i j‖ ^ 2 = Qf u := by
      rw [hQf]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsi := Real.sqrt_pos.2 (hl i)
      have hsj := Real.sqrt_pos.2 (hl j)
      unfold Ctil
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hsi hsj), div_pow,
        mul_pow, Real.sq_sqrt (hl i).le, Real.sq_sqrt (hl j).le]
      have e : (V)ᴴ * (M * cp C u * Mᴴ) * V = Wᴴ * cp C u * W := by
        rw [hWdef]; unfold Wfr
        rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]; rfl
      rw [← hVdef, e, ← hldef]
      have := (hl i).ne'
      have := (hl j).ne'
      field_simp
    rw [hQeq, Rqc.specSum_of_isHermitian hρ.1, ← hldef] at hR
    have htr : (M * (1 + cp C u) * Mᴴ).trace.re = T + af u := by
      have e : (M * cp C u * Mᴴ).trace = (N * cp C u).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.trace_add, Complex.add_re, e, haf]
    have hQ0 : 0 ≤ Qf u := by
     rw [hQf]
     exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (whalf_pos (hl i) (hl j)).le (sq_nonneg _)
    have hLb : |Lf u| ≤ ε * S := by
      rw [← hPhtr, hLf]; exact abs_re_trace_le_h hPhpsd hlo' hup'
    have hab : |af u| ≤ ε * T := by
      rw [← hNtr, haf]; exact abs_re_trace_le_h hNpsd hlo' hup'
    have hsc := scalar_pw S (Rqc.specSum Real.sqrt (M * (1 + cp C u) * Mᴴ)) (Lf u) (Qf u)
      (af u) T s ε hT hs hε0 hε1 hS0 hLb hab hQ0 (by rw [hLf]; linarith)
    have hTa : 0 < T + af u := by have := (abs_le.mp hab).1; nlinarith
    have e : mhn (M * (1 + cp C u) * Mᴴ)
        = Rqc.specSum Real.sqrt (M * (1 + cp C u) * Mᴴ) / (s * √(1 + af u / T)) := by
      unfold mhn
      rw [htr, hsdef, ← Real.sqrt_mul (by positivity)]
      congr 2
      field_simp
    rw [e, hk1, hk2, hk3, hk4, hk5]
    exact hsc
  -- integrate
  have ig : Integrable (fun u => S / s + k1 * Lf u + k2 * af u + k3 * (Lf u * af u)
      + k4 * af u ^ 2 - k5 * Qf u) haarU :=
    (((((integrable_const (S / s)).add (iL.const_mul k1)).add (ia.const_mul k2)).add
      (iLa.const_mul k3)).add (ia2.const_mul k4)).sub (iQ.const_mul k5)
  have hmono : ∫ u, mhn (M * (1 + cp C u) * Mᴴ) ∂haarU ≤ ∫ u, (S / s + k1 * Lf u + k2 * af u
      + k3 * (Lf u * af u) + k4 * af u ^ 2 - k5 * Qf u) ∂haarU :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => mhn_nonneg _) ig
      (Filter.Eventually.of_forall hpw)
  have hint : ∫ u, (S / s + k1 * Lf u + k2 * af u + k3 * (Lf u * af u) + k4 * af u ^ 2
      - k5 * Qf u) ∂haarU = S / s + k1 * ∫ u, Lf u ∂haarU + k2 * ∫ u, af u ∂haarU
        + k3 * ∫ u, Lf u * af u ∂haarU + k4 * ∫ u, af u ^ 2 ∂haarU - k5 * ∫ u, Qf u ∂haarU :=
    integral_lin6 Lf af (fun u => Lf u * af u) (fun u => af u ^ 2) Qf iL ia iLa ia2 iQ _ _ _ _ _ _
  -- the five integrals
  have IL : ∫ u, Lf u ∂haarU = 0 := by
    rw [hLf]
    rw [integral_re_haarU (continuous_trace_cp _ C), int_cp_lin _ _ hd0, hC0]; simp
  have Ia : ∫ u, af u ∂haarU = 0 := by
    rw [haf]
    rw [integral_re_haarU (continuous_trace_cp _ C), int_cp_lin _ _ hd0, hC0]; simp
  have ILa : -(p₂ * S * T) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) ≤ ∫ u, Lf u * af u ∂haarU := by
    have hpt : ∀ u, Lf u * af u = ((Ph * cp C u).trace * (N * cp C u).trace).re := by
      intro u
      rw [hLf, haf, Complex.mul_re, im_trace_mul_herm hPhh (cp_herm hC u), zero_mul, sub_zero]
    simp_rw [hpt]
    have hc : Continuous fun u : UG d => (Ph * cp C u).trace * (N * cp C u).trace :=
      (continuous_trace_cp _ C).mul (continuous_trace_cp _ C)
    rw [integral_re_haarU hc, int_cp_prod _ _ _ hd hC0,
      trace_mul_herm_eq hC hC, trace_mul_herm_eq hPhh hNh, trace_herm_eq hPhh, trace_herm_eq hNh,
      hPhtr, hNtr, ← hp₂def]
    have hX := Rqc.re_trace_mul_nonneg hPhpsd hNpsd
    set X := (Ph * N).trace.re
    have e : ((p₂ : ℂ) * ((d : ℂ) * (X : ℂ) - (S : ℂ) * (T : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))
        = ((p₂ * (d * X - S * T) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]
    apply div_le_div_of_nonneg_right _ hD.le
    have := mul_nonneg hp (mul_nonneg hdpos.le hX)
    linarith
  have Ia2 : ∫ u, af u ^ 2 ∂haarU ≤ p₂ * T ^ 2 / ((d : ℝ) ^ 2 - 1) := by
    have hpt : ∀ u, af u ^ 2 = ((N * cp C u).trace * (N * cp C u).trace).re := by
      intro u
      rw [haf, Complex.mul_re, im_trace_mul_herm hNh (cp_herm hC u), zero_mul, sub_zero, sq]
    simp_rw [hpt]
    have hc : Continuous fun u : UG d => (N * cp C u).trace * (N * cp C u).trace :=
      (continuous_trace_cp _ C).mul (continuous_trace_cp _ C)
    rw [integral_re_haarU hc, int_cp_prod _ _ _ hd hC0,
      trace_mul_herm_eq hC hC, trace_mul_herm_eq hNh hNh, trace_herm_eq hNh, hNtr, ← hp₂def]
    have hY : (N * N).trace.re ≤ T ^ 2 := by
      have h := qf_le_one hN hd0
      unfold qf at h
      rw [hNtr, div_le_one (by positivity)] at h
      exact h
    set Y := (N * N).trace.re
    have e : ((p₂ : ℂ) * ((d : ℂ) * (Y : ℂ) - (T : ℂ) * (T : ℂ)) / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)))
        = ((p₂ * (d * Y - T * T) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re, div_le_div_iff₀ hD hd21]
    have : p₂ * (d * Y - T * T) ≤ p₂ * (d * T ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hp
      have := mul_le_mul_of_nonneg_left hY hdpos.le
      linarith [mul_self_nonneg T]
    calc p₂ * (d * Y - T * T) * ((d : ℝ) ^ 2 - 1) ≤ p₂ * (d * T ^ 2) * ((d : ℝ) ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right this hd21.le
      _ = p₂ * T ^ 2 * ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by ring
  have IQ : p₂ * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) *
      ((∑ i, ∑ j, √(min (l i) (l j))) / 8) ≤ ∫ u, Qf u ∂haarU := by
    have iij : ∀ i j, Integrable (fun u => whalf (l i) (l j) * ‖(Wᴴ * cp C u * W) i j‖ ^ 2) haarU :=
      fun i j => (integrable_haarU_of_continuous _ (((((continuous_const.matrix_mul
        (continuous_cp C)).matrix_mul continuous_const).matrix_elem i j).norm.pow 2))).const_mul _
    rw [hQf]
    show _ ≤ ∫ u, ∑ i, ∑ j, whalf (l i) (l j) * ‖(Wᴴ * cp C u * W) i j‖ ^ 2 ∂haarU
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iij i j]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => iij i j]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [integral_const_mul]
    have h1 := int_normK_sq_ge hρ hC hC0 hd i j
    have h2 := whalf_mul_ge (hl i) (hl j)
    have hw := (whalf_pos (hl i) (hl j)).le
    have hk : 0 ≤ p₂ * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
      apply div_nonneg _ hD.le; exact mul_nonneg hp (by linarith)
    calc p₂ * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) * (√(min (l i) (l j)) / 8)
        ≤ p₂ * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) * (whalf (l i) (l j) * (l i * l j)) :=
          mul_le_mul_of_nonneg_left h2 hk
      _ = whalf (l i) (l j) * (p₂ * ((d : ℝ) - 1) * (l i * l j) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hw
  -- assemble
  have hk3' : k3 ≤ 0 := by rw [hk3]; exact neg_nonpos.2 (by positivity)
  have hk4' : 0 ≤ k4 := by rw [hk4]; unfold betaH; positivity
  have hk5' : 0 ≤ k5 := by rw [hk5]; have := Real.sqrt_nonneg (1 + ε); positivity
  have b3 := mul_le_mul_of_nonpos_left ILa hk3'
  have b4 := mul_le_mul_of_nonneg_left Ia2 hk4'
  have b5 := mul_le_mul_of_nonneg_left IQ hk5'
  have hmu := muhalf_eq hρ hd0
  rw [← hldef, ← hTdef, ← hsdef] at hmu
  have hfin : ∫ u, (S / s + k1 * Lf u + k2 * af u
      + k3 * (Lf u * af u) + k4 * af u ^ 2 - k5 * Qf u) ∂haarU ≤ S / s + k3 * (-(p₂ * S * T) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)))
      + k4 * (p₂ * T ^ 2 / ((d : ℝ) ^ 2 - 1))
      - k5 * (p₂ * ((d : ℝ) - 1) / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) *
        ((∑ i, ∑ j, √(min (l i) (l j))) / 8)) := by
    rw [hint, IL, Ia]
    linarith
  refine hmono.trans (hfin.trans (le_of_eq ?_))
  rw [hmhn, hmu]
  rw [hk3, hk4, hk5]
  unfold gammaH c1H
  have hsε : 0 < √(1 + ε) := Real.sqrt_pos.2 (by linarith)
  field_simp
  ring

/-! ## Lemma Mh + Lemma N: the cubic one-step bound -/

theorem sum_normEig {X : Mat} (hX : X.PosDef) (hd : 0 < d) : ∑ i, Rqc.normEig hX.1 i = 1 := by
  unfold Rqc.normEig
  rw [← Finset.sum_div]
  have : 0 < ∑ j, hX.1.eigenvalues j :=
    Finset.sum_pos (fun k _ => hX.eigenvalues_pos k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact div_self this.ne'

theorem normEig_nonneg {X : Mat} (hX : X.PosDef) (hd : 0 < d) (i : Fin d) :
    0 ≤ Rqc.normEig hX.1 i := by
  unfold Rqc.normEig
  have : 0 < ∑ j, hX.1.eigenvalues j :=
    Finset.sum_pos (fun k _ => hX.eigenvalues_pos k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact div_nonneg (hX.eigenvalues_pos i).le this.le

theorem normEig_le_one {X : Mat} (hX : X.PosDef) (hd : 0 < d) (i : Fin d) :
    Rqc.normEig hX.1 i ≤ 1 := by
  have h := sum_normEig hX hd
  rw [← h]
  exact Finset.single_le_sum (fun j _ => normEig_nonneg hX hd j) (Finset.mem_univ i)

/-- `m̃_{1/2} ≥ 1/√d` -/
theorem inv_sqrt_le_mhn {X : Mat} (hX : X.PosDef) (hd : 0 < d) : 1 / √(d : ℝ) ≤ mhn X := by
  rw [mhn_eq_normEig hd hX]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd := Real.sqrt_pos.2 hdR
  have hk : ∀ i, √(d : ℝ) * Rqc.normEig hX.1 i ≤ √((d : ℝ) * Rqc.normEig hX.1 i) := by
    intro i
    have h0 := normEig_nonneg hX hd i
    have h1 := normEig_le_one hX hd i
    rw [Real.sqrt_mul hdR.le]
    apply mul_le_mul_of_nonneg_left _ hsd.le
    rw [Real.le_sqrt h0 h0]; nlinarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hk i
  rw [← Finset.mul_sum, sum_normEig hX hd, mul_one] at hs
  have e : 1 / √(d : ℝ) = 1 / (d : ℝ) * √(d : ℝ) := by
    rw [eq_comm, div_mul_eq_mul_div, one_mul, div_eq_div_iff hdR.ne' hsd.ne', Real.mul_self_sqrt hdR.le,
      one_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- **One step of `m̃_{1/2}`** (Lemma Mh + Lemma N): for `B Bᴴ = 1 + C`, `C` Hermitian,
`−ε ⪯ C ⪯ ε`, `tr C = 0`, `κ = d tr C²/(d²−1)`, and `Y ≻ 0`:
`P1 B mhn Y ≤ mhn Y (1 + γκ/d) − (c₁κ/4) mhn Y ³`. -/
theorem P1_mhn_le {B C : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : C.IsHermitian)
    (hBB : B * Bᴴ = 1 + C) (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hC0 : C.trace = 0) (hd : 2 ≤ d)
    {Y : Mat} (hY : Y.PosDef) :
    Variance.P1 B mhn Y
      ≤ mhn Y * (1 + gammaH ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d)
        - c1H ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / 4 * mhn Y ^ 3 := by
  have hd0 : 0 < d := by omega
  obtain ⟨F, hF, rfl⟩ := exists_frame hY
  rw [P1_frame mhn_spectral hBB F, mhn_swap F]
  have hFu : IsUnit F := (isUnit_iff_isUnit_det F).2 hF
  have hρ : (Fᴴ * Fᴴᴴ).PosDef := by
    rw [conjTranspose_conjTranspose]
    exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 hFu)
  have hN : (Fᴴᴴ * Fᴴ).PosDef := by rw [conjTranspose_conjTranspose]; exact hY
  have h := int_mhn_frame_le hρ hN hε0 hε1 hC hlo hup hC0 hd
  simp only [conjTranspose_conjTranspose] at h
  set κ := (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)
  have hκ : 0 ≤ κ := by
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by positivity) (trace_herm_sq_re_nonneg C hC)) this.le
  have hc1 : 0 ≤ c1H ε d := by
    unfold c1H
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have := Real.sqrt_nonneg (1 + ε)
    have : 0 ≤ ((1 + ε) * √(1 + ε))⁻¹ := inv_nonneg.2 (by positivity)
    positivity
  -- Lemma N
  have hρ' : (Fᴴ * F).PosDef := by simpa using hρ
  have hnash := nash_half hd0 (fun i => (d : ℝ) * Rqc.normEig hρ'.1 i)
    (fun i => mul_nonneg (Nat.cast_nonneg d) (normEig_nonneg hρ' hd0 i))
    (by rw [← Finset.mul_sum, sum_normEig hρ' hd0, mul_one])
  have hm : mhalf (fun i => (d : ℝ) * Rqc.normEig hρ'.1 i) = mhn (Fᴴ * F) := by
    rw [mhn_eq_normEig hd0 hρ']; rfl
  rw [hm] at hnash
  have hcube := mul_le_mul_of_nonneg_left hnash (mul_nonneg hc1 hκ)
  refine h.trans ?_
  linarith

/-! ## Iteration along the walk -/

theorem Emhn_le_abs {B C : Mat} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : C.IsHermitian)
    (hBB : B * Bᴴ = 1 + C) (hlo : (C + ε • (1 : Mat)).PosSemidef)
    (hup : (ε • (1 : Mat) - C).PosSemidef) (hC0 : C.trace = 0) (hd : 2 ≤ d)
    (hB : IsUnit B.det) (t : ℕ) :
    ∫ V, mhn (Walk.X B t V) ∂Walk.P t
      ≤ (1 + gammaH ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d) ^ t
        / √(1 + 2 * (c1H ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / 4) * t
          / (1 + gammaH ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d)) := by
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set κ := (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hκdef
  have hκ : 0 ≤ κ := by
    have : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
    exact div_nonneg (mul_nonneg (by positivity) (trace_herm_sq_re_nonneg C hC)) this.le
  have hc1 : 0 ≤ c1H ε d := by
    unfold c1H
    have : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have := Real.sqrt_nonneg (1 + ε)
    have : 0 ≤ ((1 + ε) * √(1 + ε))⁻¹ := inv_nonneg.2 (by positivity)
    positivity
  have hγ : 0 ≤ gammaH ε d := by unfold gammaH betaH; positivity
  set lam := 1 + gammaH ε d * κ / d with hlam
  set h := c1H ε d * κ / 4 with hh
  have hlam1 : 1 ≤ lam := by
    have : 0 ≤ gammaH ε d * κ / d := by positivity
    linarith
  have hh0 : 0 ≤ h := by positivity
  set u : ℕ → ℝ := fun k => ∫ V, mhn (Walk.X B k V) ∂Walk.P k with hudef
  have cX : ∀ k, Continuous fun V => mhn (Walk.X B k V) := fun k => WinReg_mhn.continuous_X hB k
  have iX : ∀ k, Integrable (fun V => mhn (Walk.X B k V)) (Walk.P k) := fun k =>
    Walk.integrable_of_continuous_path (cX k)
  have hle : ∀ k, u k ≤ 1 := by
    intro k
    have := integral_mono (iX k) (integrable_const (1 : ℝ))
      (fun V => mhn_le_one hd0 (Walk.X_posDef B hB k V))
    simpa using this
  have hpos : ∀ k, 0 < u k := by
    intro k
    have := integral_mono (integrable_const (1 / √(d : ℝ))) (iX k)
      (fun V => inv_sqrt_le_mhn (Walk.X_posDef B hB k V) hd0)
    have h2 : 0 < 1 / √(d : ℝ) := by
      have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < d); positivity
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith
  have hstep : ∀ k, u (k + 1) ≤ lam * u k - h * u k ^ 3 := by
    intro k
    have e : u (k + 1) = ∫ V, Variance.P1 B mhn (Walk.X B k V) ∂Walk.P k :=
      Variance.integral_X_succ_W WinReg_mhn hB k
    rw [e]
    have iP : Integrable (fun V => Variance.P1 B mhn (Walk.X B k V)) (Walk.P k) :=
      Walk.integrable_of_continuous_path ((WinReg_mhn.P1step hB).continuous_X hB k)
    have i3 : Integrable (fun V => mhn (Walk.X B k V) ^ 3) (Walk.P k) :=
      Walk.integrable_of_continuous_path ((cX k).pow 3)
    have iR : Integrable (fun V => lam * mhn (Walk.X B k V) - h * mhn (Walk.X B k V) ^ 3)
        (Walk.P k) := ((iX k).const_mul _).sub (i3.const_mul _)
    have h1 := integral_mono iP iR (fun V => by
      have := P1_mhn_le hε0 hε1 hC hBB hlo hup hC0 hd (Walk.X_posDef B hB k V)
      rw [← hκdef] at this
      show _ ≤ lam * _ - h * _
      rw [hlam, hh]; linarith)
    rw [integral_sub ((iX k).const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    -- Jensen for the cube
    have hJ : u k ^ 3 ≤ ∫ V, mhn (Walk.X B k V) ^ 3 ∂Walk.P k := by
      set w := u k
      have hw : 0 ≤ w := (hpos k).le
      have iD : Integrable (fun V => mhn (Walk.X B k V) - w) (Walk.P k) :=
        (iX k).sub (integrable_const w)
      have iT : Integrable (fun V => w ^ 3 + 3 * w ^ 2 * (mhn (Walk.X B k V) - w)) (Walk.P k) :=
        (integrable_const _).add (iD.const_mul _)
      have hm := integral_mono iT i3 (fun V => by
        have h0 := mhn_nonneg (Walk.X B k V)
        show _ ≤ mhn (Walk.X B k V) ^ 3
        nlinarith [sq_nonneg (mhn (Walk.X B k V) - w), mul_nonneg (sq_nonneg
          (mhn (Walk.X B k V) - w)) (add_nonneg h0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw))])
      rw [integral_add (integrable_const _) (iD.const_mul _),
        integral_const_mul, integral_sub (iX k) (integrable_const w)] at hm
      simp only [integral_const, probReal_univ, one_smul] at hm
      have : ∫ V, mhn (Walk.X B k V) ∂Walk.P k = w := rfl
      rw [this, sub_self, mul_zero, add_zero] at hm
      exact hm
    have := mul_le_mul_of_nonneg_left hJ hh0
    show _ ≤ lam * u k - h * u k ^ 3
    linarith
  rcases hh0.lt_or_eq with hhp | hhz
  · exact ode_step u lam h hlam1 hhp hpos hle hstep t
  · rw [← hhz, mul_zero, zero_mul, zero_div, add_zero, Real.sqrt_one, div_one]
    exact (hle t).trans (one_le_pow₀ hlam1)

/-- **`E m̃_{1/2}(ρ_t) ≤ e^{0.4268 τ/d}/√(1 + 0.05602 τ)`** for `tr BᴴB = d`, `d ≥ 16`,
`ε ≤ 1/33`, `τ = κ t` (od_note Theorem mom (c)). -/
theorem Emhn_le (B : Mat) (hd : 16 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ V, mhn (Walk.X B t V) ∂Walk.P t
      ≤ Real.exp (0.4268 * (Rqc.PowerSums.κ d (Setting.stepC B) * t) / d)
        / √(1 + 0.05602 * (Rqc.PowerSums.κ d (Setting.stepC B) * t)) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε < 1 := by linarith
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε := fun i => by
    have h := norm_le_pi_norm (Setting.stepC B) i
    rwa [Real.norm_eq_abs] at h
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  have hlo1 : 0 < 1 - ε := by linarith
  have hB : IsUnit B.det := by
    have hApd : (Bᴴ * B).PosDef := by
      have e : Bᴴ * B = (1 - ε) • (1 : Mat) + (Bᴴ * B - (1 - ε) • (1 : Mat)) := by abel
      rw [e]
      exact (PosDef.one.smul hlo1).add_posSemidef
        (Variance.psd_sub_of_eig_ge (isHermitian_conjTranspose_mul_self B) fun i => (heig' i).1)
    have hdet := hApd.det_pos
    rw [det_mul, det_conjTranspose] at hdet
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact lt_irrefl _ hdet
  set C : Mat := B * Bᴴ - 1 with hCdef
  have hBB : B * Bᴴ = 1 + C := by rw [hCdef]; abel
  have hC : C.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hCdef, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hH' := isHermitian_mul_conjTranspose_self B
  have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
    rw [Variance.eig_mul_conj_eq B]; exact heig' i
  have hup : (ε • (1 : Mat) - C).PosSemidef := by
    have e : ε • (1 : Mat) - C = (1 + ε) • (1 : Mat) - B * Bᴴ := by
      rw [hCdef, add_smul, one_smul]; abel
    rw [e]; exact Variance.psd_sub_of_eig_le hH' fun i => (heigBB i).2
  have hlw : (C + ε • (1 : Mat)).PosSemidef := by
    have e : C + ε • (1 : Mat) = B * Bᴴ - (1 - ε) • (1 : Mat) := by
      rw [hCdef, sub_smul, one_smul]; abel
    rw [e]; exact Variance.psd_sub_of_eig_ge hH' fun i => (heigBB i).1
  have hC0 : C.trace = 0 := Route2.trace_C_zero B htr
  have hp2 : (C * C).trace.re = Rqc.PowerSums.p (Setting.stepC B) 2 := Route2.p2_eq_trace B
  have h := Emhn_le_abs hε0 hε1 hC hBB hlw hup hC0 (by omega) hB t
  have hκe : (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) = Rqc.PowerSums.κ d (Setting.stepC B) := by
    rw [hp2]; rfl
  rw [hκe] at h
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hd21 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hκ0 : 0 ≤ κ := by
    rw [hκdef]; unfold Rqc.PowerSums.κ
    exact div_nonneg (mul_nonneg hdpos.le (Rqc.PowerSums.p2_nonneg _)) hd21.le
  have hκε : κ ≤ 1.004 * ε ^ 2 := by
    rw [hκdef]; unfold Rqc.PowerSums.κ
    rw [div_le_iff₀ hd21]
    have hp := Rqc.PowerSums.p2_le (Setting.stepC B)
    rw [← hεdef] at hp
    have h1 : (d : ℝ) * Rqc.PowerSums.p (Setting.stepC B) 2 ≤ d * (d * ε ^ 2) :=
      mul_le_mul_of_nonneg_left hp hdpos.le
    have h2 : (d : ℝ) * (d * ε ^ 2) ≤ 1.004 * ε ^ 2 * ((d : ℝ) ^ 2 - 1) := by
      have : (0 : ℝ) ≤ ε ^ 2 * (0.004 * (d : ℝ) ^ 2 - 1.004) := by
        apply mul_nonneg (sq_nonneg _); nlinarith
      nlinarith
    linarith
  have hγ := gamma_le ε d hε0 hε (by linarith)
  have hγ0 : 0 ≤ gammaH ε d := by unfold gammaH betaH; positivity
  have hc1 := c1_ge ε d hε0 hε (by linarith)
  have hlamle := lam_le ε d κ hε0 hε (by linarith) hκ0 hκε
  set lam := 1 + gammaH ε d * κ / d with hlam
  have hlam1 : 1 ≤ lam := by
    have : 0 ≤ gammaH ε d * κ / d := by positivity
    linarith
  have hch := ch_ge (c1H ε d) lam hc1 (by linarith) hlamle
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  -- numerator: `λᵗ ≤ exp(γκt/d) ≤ exp(0.4268 τ/d)`
  have hnum : lam ^ t ≤ Real.exp (0.4268 * (κ * t) / d) := by
    have h1 : lam ≤ Real.exp (gammaH ε d * κ / d) := by
      rw [hlam]; linarith [Real.add_one_le_exp (gammaH ε d * κ / d)]
    have h2 : lam ^ t ≤ Real.exp (gammaH ε d * κ / d) ^ t :=
      pow_le_pow_left₀ (by linarith) h1 t
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.2 ?_)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hdpos]
    have := mul_le_mul_of_nonneg_right hγ (mul_nonneg hκ0 ht0)
    nlinarith
  -- denominator
  have hden : 1 + 0.05602 * (κ * t) ≤ 1 + 2 * (c1H ε d * κ / 4) * t / lam := by
    have e : 2 * (c1H ε d * κ / 4) * t / lam = c1H ε d / (2 * lam) * (κ * t) := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hch (mul_nonneg hκ0 ht0)
    linarith
  have hs1 : 0 < √(1 + 0.05602 * (κ * t)) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(1 + 0.05602 * (κ * t)) ≤ √(1 + 2 * (c1H ε d * κ / 4) * t / lam) :=
    Real.sqrt_le_sqrt hden
  refine h.trans ?_
  calc lam ^ t / √(1 + 2 * (c1H ε d * κ / 4) * t / lam)
      ≤ lam ^ t / √(1 + 0.05602 * (κ * t)) :=
        div_le_div_of_nonneg_left (by positivity) hs1 hs2
    _ ≤ _ := div_le_div_of_nonneg_right hnum hs1.le

end Od

#print axioms Od.int_cp_prod
#print axioms Od.int_cp_PCQC
#print axioms Od.int_mhn_frame_le
#print axioms Od.P1_mhn_le
#print axioms Od.Emhn_le_abs
#print axioms Od.Emhn_le
