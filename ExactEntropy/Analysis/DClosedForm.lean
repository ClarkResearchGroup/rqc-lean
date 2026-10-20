import ExactEntropy.EulerMaclaurin
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import RqcLean.Analysis.EulerMaclaurin

/-!
# Closed form of `EulerMaclaurin.D`

`D τ = γ + log τ + E₁(τ) - 1 + (1 - e^{-τ})/τ` for `τ > 0`, where `E₁` is the exponential
integral.  Route: `Γ'(1) = ∫₀^∞ e^{-v} log v dv = -γ` (from `Complex.hasDerivAt_GammaIntegral`
and `Real.hasDerivAt_Gamma_one`); split this integral at `τ` and integrate by parts on each
piece, which gives `∫₀^τ (1-e^{-v})/v dv = γ + log τ + E₁(τ)`; finally rescale `v = τ u`.
-/

namespace DClosedForm
open Real MeasureTheory Set Filter Topology

/-- `∫₀^∞ e^{-v} log v dv = Γ'(1) = -γ`. -/
theorem integral_exp_neg_mul_log :
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * Real.log v = -eulerMascheroniConstant := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)
  have hev : Complex.Gamma =ᶠ[𝓝 1] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have h2 := h1.congr_of_eventuallyEq hev
  rw [← Complex.ofReal_one] at h2
  have h3 := h2.real_of_complex
  have h4 := h3.unique (Real.hasDerivAt_Gamma_one)
  rw [← h4]
  simp only [Complex.ofReal_one, sub_self, Complex.cpow_zero, one_mul]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  simp_rw [mul_comm]

/-- exponential integral `E₁(τ) = ∫_τ^∞ e^{−u}/u du` -/
noncomputable def E1 (τ : ℝ) : ℝ := ∫ u in Ioi τ, Real.exp (-u) / u

/-- `u ↦ e^{-u}/u` is integrable on `(τ, ∞)` for `τ > 0`. -/
theorem integrableOn_exp_neg_div {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun u => Real.exp (-u) / u) (Ioi τ) := by
  have hi : IntegrableOn (fun u : ℝ => τ⁻¹ * Real.exp (-1 * u)) (Ioi τ) :=
    (exp_neg_integrableOn_Ioi τ one_pos).const_mul _
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id
      (ne_of_gt (hτ.trans hu))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hτ.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hu0.le), neg_one_mul,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hτ (le_of_lt hu)) (Real.exp_pos _).le

/-- `v ↦ e^{-v} log v` is integrable on `(τ, ∞)` for `τ > 0`. -/
theorem integrableOn_exp_neg_mul_log_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun v => Real.exp (-v) * Real.log v) (Ioi τ) := by
  have hG : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi τ) := by
    have := (Real.GammaIntegral_convergent (s := 2) two_pos).mono_set (Ioi_subset_Ioi hτ.le)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    norm_num
  have hi : IntegrableOn (fun v : ℝ => |Real.log τ| * Real.exp (-1 * v) + Real.exp (-v) * v)
      (Ioi τ) := ((exp_neg_integrableOn_Ioi τ one_pos).const_mul _).add hG
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.mul
      (Real.continuousAt_log (ne_of_gt (hτ.trans hu)))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hτ.trans hu
    have hlog : |Real.log u| ≤ |Real.log τ| + u := by
      have h1 : Real.log τ ≤ Real.log u := Real.log_le_log hτ (le_of_lt hu)
      have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log τ)]
      · linarith [abs_nonneg (Real.log τ)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
    nlinarith [Real.exp_pos (-u)]

/-- `F₁(v) = (e^{-v} - 1) log v = g 1 v · (v log v)`, continuous on `ℝ`. -/
theorem F1_eq (v : ℝ) :
    (Real.exp (-v) - 1) * Real.log v = Rqc.EulerMaclaurin.g 1 v * (v * Real.log v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [Rqc.EulerMaclaurin.g_of_ne hv, neg_one_mul]
    field_simp

theorem continuous_F1 : Continuous fun v : ℝ => (Real.exp (-v) - 1) * Real.log v := by
  simp_rw [F1_eq]
  exact (Rqc.EulerMaclaurin.contDiff_g 1 (n := 0)).continuous.mul Real.continuous_mul_log

/-- Lower piece: `∫₀^τ e^{-v} log v = ∫₀^τ (e^{-v}-1)/v - (e^{-τ}-1) log τ`. -/
theorem integral_lower {τ : ℝ} (hτ : 0 < τ) :
    ∫ v in (0 : ℝ)..τ, Real.exp (-v) * Real.log v =
      (∫ v in (0 : ℝ)..τ, Rqc.EulerMaclaurin.g 1 v) - (Real.exp (-τ) - 1) * Real.log τ := by
  have hint1 : IntervalIntegrable (fun v => Real.exp (-v) * Real.log v) volume 0 τ :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hint2 : IntervalIntegrable (Rqc.EulerMaclaurin.g 1) volume 0 τ :=
    (Rqc.EulerMaclaurin.contDiff_g 1 (n := 0)).continuous.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
    continuous_F1.continuousOn
    (f' := fun v => -(Real.exp (-v) * Real.log v) + Rqc.EulerMaclaurin.g 1 v)
    (fun x hx => by
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      have h := (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).sub_const 1).mul
        (Real.hasDerivAt_log hx0)
      refine (h : HasDerivAt (fun v => (Real.exp (-v) - 1) * Real.log v) _ x).congr_deriv ?_
      rw [Rqc.EulerMaclaurin.g_of_ne hx0, neg_one_mul]
      simp only [Function.comp_apply]
      field_simp)
    (hint1.neg.add hint2)
  have hint1' : IntervalIntegrable (fun v => -(Real.exp (-v) * Real.log v)) volume 0 τ := hint1.neg
  rw [intervalIntegral.integral_add hint1' hint2, intervalIntegral.integral_neg] at hFTC
  simp only [Real.log_zero, mul_zero, sub_zero] at hFTC
  linarith

/-- Upper piece: `∫_τ^∞ e^{-v} log v = E₁(τ) + e^{-τ} log τ`. -/
theorem integral_upper {τ : ℝ} (hτ : 0 < τ) :
    ∫ v in Ioi τ, Real.exp (-v) * Real.log v = E1 τ + Real.exp (-τ) * Real.log τ := by
  have hint1 := integrableOn_exp_neg_mul_log_Ioi hτ
  have hint2 := integrableOn_exp_neg_div hτ
  have hlim : Tendsto (fun v : ℝ => -(Real.exp (-v) * Real.log v)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg ?_
    have hup := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with v hv
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hv)
    · filter_upwards [eventually_ge_atTop 1] with v hv
      have : Real.log v ≤ v := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      rw [pow_one, mul_comm v]
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun v : ℝ => -(Real.exp (-v) * Real.log v))
    (f' := fun v => Real.exp (-v) * Real.log v - Real.exp (-v) / v)
    (fun x hx => by
      have hx0 : x ≠ 0 := ne_of_gt (hτ.trans_le hx)
      have h := (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul
        (Real.hasDerivAt_log hx0)).neg
      refine (h : HasDerivAt (fun v => -(Real.exp (-v) * Real.log v)) _ x).congr_deriv ?_
      simp only [Function.comp_apply]
      field_simp
      ring)
    (hint1.sub hint2) hlim
  rw [integral_sub hint1 hint2] at hFTC
  unfold E1
  linarith

/-- `Ein(τ) = ∫₀^τ (1-e^{-v})/v dv = γ + log τ + E₁(τ)`, stated with `g 1 v = (e^{-v}-1)/v`. -/
theorem integral_g_one {τ : ℝ} (hτ : 0 < τ) :
    -(∫ v in (0 : ℝ)..τ, Rqc.EulerMaclaurin.g 1 v) = eulerMascheroniConstant + Real.log τ + E1 τ := by
  have hint0 : IntegrableOn (fun v => Real.exp (-v) * Real.log v) (Ioc 0 τ) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le]
    exact intervalIntegral.intervalIntegrable_log'.continuousOn_mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := τ))
    measurableSet_Ioi hint0 (integrableOn_exp_neg_mul_log_Ioi hτ)
  rw [Ioc_union_Ioi_eq_Ioi hτ.le, integral_exp_neg_mul_log, ← intervalIntegral.integral_of_le hτ.le,
    integral_lower hτ, integral_upper hτ] at hsplit
  linarith

/-- Scaling: `g τ u = τ · g 1 (τ u)`. -/
theorem g_scale {τ : ℝ} (hτ : 0 < τ) (u : ℝ) : Rqc.EulerMaclaurin.g τ u = τ * Rqc.EulerMaclaurin.g 1 (τ * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Rqc.EulerMaclaurin.g_zero]
  · have hτu : τ * u ≠ 0 := mul_ne_zero hτ.ne' hu
    rw [Rqc.EulerMaclaurin.g_of_ne hu, Rqc.EulerMaclaurin.g_of_ne hτu]
    field_simp

theorem integral_g {τ : ℝ} (hτ : 0 < τ) :
    ∫ u in (0 : ℝ)..1, Rqc.EulerMaclaurin.g τ u = ∫ v in (0 : ℝ)..τ, Rqc.EulerMaclaurin.g 1 v := by
  simp_rw [g_scale hτ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hτ.ne',
    smul_eq_mul, mul_zero, mul_one, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]

theorem D_eq (τ : ℝ) (hτ : 0 < τ) :
    EulerMaclaurin.D τ =
      eulerMascheroniConstant + Real.log τ + E1 τ - 1 + (1 - Real.exp (-τ)) / τ := by
  unfold EulerMaclaurin.D
  rw [integral_g hτ, integral_g_one hτ]

end DClosedForm

#print axioms DClosedForm.D_eq
