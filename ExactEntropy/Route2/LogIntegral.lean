import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Filter Topology

namespace Route2

private lemma hasDerivAt_logdiff (x u : ℝ) (hx : 0 < x) (hu : u ∈ Set.Ici (0:ℝ)) :
    HasDerivAt (fun u => Real.log (1 + u) - Real.log (x + u)) ((1 + u)⁻¹ - (x + u)⁻¹) u := by
  have h1 : (0:ℝ) < 1 + u := by simp at hu; linarith
  have h2 : (0:ℝ) < x + u := by simp at hu; linarith
  have a := ((hasDerivAt_id u).const_add 1).log h1.ne'
  have b := ((hasDerivAt_id u).const_add x).log h2.ne'
  convert a.sub b using 1
  · rfl
  · simp [one_div]

private lemma tendsto_logdiff (x : ℝ) (hx : 0 < x) :
    Tendsto (fun u => Real.log (1 + u) - Real.log (x + u)) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => (1 + u) / (x + u)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => (x - 1) / (x + u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop x tendsto_id)
    have h2 := (tendsto_const_nhds (x := (1:ℝ))).sub h1
    simp only [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp [(by linarith : x + u ≠ 0)]
    ring
  have : Tendsto (fun u => Real.log ((1 + u) / (x + u))) atTop (𝓝 (Real.log 1)) :=
    ((Real.continuousAt_log one_ne_zero).tendsto).comp h
  refine (this.congr' ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [Real.log_div (by linarith) (by linarith)]

private lemma integrableOn_resolvent_diff (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => (1 + u)⁻¹ - (x + u)⁻¹) (Set.Ioi 0) := by
  have hF := fun u hu => hasDerivAt_logdiff x u hx hu
  have hlim := tendsto_logdiff x hx
  rcases le_total 1 x with h | h
  · refine integrableOn_Ioi_deriv_of_nonneg' hF (fun u hu => ?_) hlim
    have hu' : (0:ℝ) < u := by simpa using hu
    have : (x + u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  · have hF' : ∀ u ∈ Set.Ici (0:ℝ), HasDerivAt (fun u => -(Real.log (1 + u) - Real.log (x + u)))
        (-((1 + u)⁻¹ - (x + u)⁻¹)) u := fun u hu => (hF u hu).neg
    have hlim' := hlim.neg
    simp only [neg_zero] at hlim'
    have := integrableOn_Ioi_deriv_of_nonneg' hF' (fun u hu => by
      have hu' : (0:ℝ) < u := by simpa using hu
      have : (1 + u)⁻¹ ≤ (x + u)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      linarith) hlim'
    exact this.neg.congr_fun (fun u _ => by simp) measurableSet_Ioi

/-- `∫₀^∞ (1/(1+u) − 1/(x+u)) du = log x`. -/
theorem integral_log_resolvent (x : ℝ) (hx : 0 < x) :
    ∫ u in Set.Ioi (0:ℝ), ((1 + u)⁻¹ - (x + u)⁻¹) = Real.log x := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (hasDerivAt_logdiff x · hx)
    (integrableOn_resolvent_diff x hx) (tendsto_logdiff x hx)]
  simp

private lemma sq_resolvent_aux (a : ℝ) (ha : 0 < a) :
    (∀ u ∈ Set.Ici (0:ℝ), HasDerivAt (fun u => -(a ^ 2 / (a + u))) (a ^ 2 / (a + u) ^ 2) u) ∧
    Tendsto (fun u => -(a ^ 2 / (a + u))) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have h2 : (0:ℝ) < a + u := by simp at hu; linarith
    have := ((hasDerivAt_id u).const_add a).inv h2.ne'
    convert (this.const_mul (a ^ 2)).neg using 1
    · funext v; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  · have := (tendsto_const_nhds (x := a ^ 2)).div_atTop
      (tendsto_atTop_add_const_left atTop a tendsto_id)
    simpa using this.neg

theorem integrableOn_sq_resolvent (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => a ^ 2 / (a + u) ^ 2) (Set.Ioi 0) := by
  obtain ⟨hF, hlim⟩ := sq_resolvent_aux a ha
  exact integrableOn_Ioi_deriv_of_nonneg' hF (fun u _ => by positivity) hlim

/-- `∫₀^∞ a²/(a+u)² du = a`. -/
theorem integral_sq_resolvent (a : ℝ) (ha : 0 < a) :
    ∫ u in Set.Ioi (0:ℝ), a ^ 2 / (a + u) ^ 2 = a := by
  obtain ⟨hF, hlim⟩ := sq_resolvent_aux a ha
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF (integrableOn_sq_resolvent a ha) hlim]
  field_simp; ring

/-- Schur weight bound: `∫₀^∞ lμ/((l+u)(μ+u)) du ≤ √(lμ)`. Proved by the pointwise
inequality `fg ≤ (t f² + g²/t)/2` with `t = √(μ/l)`, equivalent to Cauchy–Schwarz here. -/
theorem schur_weight_le (l m : ℝ) (hl : 0 < l) (hm : 0 < m) :
    ∫ u in Set.Ioi (0:ℝ), l * m / ((l + u) * (m + u)) ≤ Real.sqrt (l * m) := by
  set t : ℝ := Real.sqrt (m / l) with ht
  have htpos : 0 < t := Real.sqrt_pos.2 (div_pos hm hl)
  have htsq : t ^ 2 = m / l := Real.sq_sqrt (div_pos hm hl).le
  have hint : IntegrableOn (fun u : ℝ => (t / 2) * (l ^ 2 / (l + u) ^ 2)
      + (1 / (2 * t)) * (m ^ 2 / (m + u) ^ 2)) (Set.Ioi 0) :=
    ((integrableOn_sq_resolvent l hl).const_mul _).add
      ((integrableOn_sq_resolvent m hm).const_mul _)
  have hval : ∫ u in Set.Ioi (0:ℝ), ((t / 2) * (l ^ 2 / (l + u) ^ 2)
      + (1 / (2 * t)) * (m ^ 2 / (m + u) ^ 2)) = Real.sqrt (l * m) := by
    rw [integral_add ((integrableOn_sq_resolvent l hl).const_mul _)
      ((integrableOn_sq_resolvent m hm).const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_resolvent l hl, integral_sq_resolvent m hm]
    have h1 : t * l = Real.sqrt (l * m) := by
      have : t * l = Real.sqrt (m / l * l ^ 2) := by
        rw [Real.sqrt_mul (div_pos hm hl).le, Real.sqrt_sq hl.le]
      rw [this]; congr 1; field_simp
    have h2 : m / t = Real.sqrt (l * m) := by
      have h3 : m = t ^ 2 * l := by rw [htsq]; field_simp
      rw [← h1, div_eq_iff htpos.ne']; linear_combination h3
    calc t / 2 * l + 1 / (2 * t) * m = (t * l + m / t) / 2 := by field_simp
      _ = _ := by rw [h1, h2]; ring
  rw [← hval]
  refine integral_mono_of_nonneg ?_ hint ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have : (0:ℝ) < u := hu
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    have hlu : 0 < l + u := by linarith
    have hmu : 0 < m + u := by linarith
    set f := l / (l + u)
    set g := m / (m + u)
    have : l * m / ((l + u) * (m + u)) = f * g := by simp only [f, g]; field_simp
    have e1 : l ^ 2 / (l + u) ^ 2 = f ^ 2 := by simp only [f]; field_simp
    have e2 : m ^ 2 / (m + u) ^ 2 = g ^ 2 := by simp only [g]; field_simp
    rw [this, e1, e2]
    have : (t / 2) * f ^ 2 + (1 / (2 * t)) * g ^ 2 - f * g = (t * f - g) ^ 2 / (2 * t) := by
      field_simp; ring
    have : 0 ≤ (t * f - g) ^ 2 / (2 * t) := by positivity
    linarith

/-- Eigen-sum form of the logarithm integral. -/
theorem sum_mul_log_eq_integral {ι : Type*} (s : Finset ι) (w l : ι → ℝ)
    (hl : ∀ i, 0 < l i) :
    ∑ i ∈ s, w i * Real.log (l i)
      = ∫ u in Set.Ioi (0:ℝ), ∑ i ∈ s, w i * ((1 + u)⁻¹ - (l i + u)⁻¹) := by
  rw [integral_finsetSum _ (fun i _ => (integrableOn_resolvent_diff (l i) (hl i)).const_mul (w i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_log_resolvent _ (hl i)]

end Route2

#print axioms Route2.integral_log_resolvent
#print axioms Route2.integral_sq_resolvent
#print axioms Route2.schur_weight_le
#print axioms Route2.sum_mul_log_eq_integral
