import ExactEntropy.EulerMaclaurin
import ExactEntropy.Analysis.DClosedForm
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import RqcLean.Analysis.EulerMaclaurin

/-!
# Elementary bounds on the profile `D(τ)`

`EulerMaclaurin.D τ = −∫₀¹ g τ u du − 1 + (1 − e^{−τ})/τ` with `g τ u = (e^{−τu} − 1)/u`, i.e.
`D(τ) = Ein(τ) − 1 + (1 − e^{−τ})/τ`, `Ein(τ) = ∫₀^τ (1 − e^{−s})/s ds`.
We show `0 ≤ D(τ) ≤ log(1 + τ)` for `τ > 0` (route: `D′(τ) = (τ + e^{−τ} − 1)/τ² ≥ 0`, `D(0⁺) = 0`, and
`(log(1+τ) − D(τ))′ ≥ 0`, using `e^x ≥ 1 + x`; see notes/derivations/all_tau/all_tau.tex, Lemma 1).
-/

open Real

namespace Final

/-! ## Derivative of `Rqc.EulerMaclaurin.g` in `τ` -/

/-- `∂/∂τ (Rqc.EulerMaclaurin.g τ u) = -exp(-τ*u)`, for every fixed `u` (including `u = 0`). -/
private lemma DBounds_hasDerivAt_g (u x : ℝ) :
    HasDerivAt (fun τ : ℝ => Rqc.EulerMaclaurin.g τ u) (-Real.exp (-x * u)) x := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h : HasDerivAt (fun τ : ℝ => -τ) (-1 : ℝ) x := (hasDerivAt_id x).neg
    simpa [Rqc.EulerMaclaurin.g_zero] using h
  · have h1 : HasDerivAt (fun τ : ℝ => -τ * u) (-u) x := by
      have := (hasDerivAt_id x).neg.mul_const u
      simpa using this
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-τ * u)) (Real.exp (-x * u) * (-u)) x := h1.exp
    have h3 : HasDerivAt (fun τ : ℝ => Real.exp (-τ * u) - 1) (Real.exp (-x * u) * (-u)) x :=
      h2.sub_const 1
    have h4 : HasDerivAt (fun τ : ℝ => (Real.exp (-τ * u) - 1) / u)
        (Real.exp (-x * u) * (-u) / u) x := h3.div_const u
    have h5 : HasDerivAt (fun τ : ℝ => (Real.exp (-τ * u) - 1) / u) (-Real.exp (-x * u)) x :=
      h4.congr_deriv (by field_simp)
    simpa [Rqc.EulerMaclaurin.g_of_ne hu] using h5

/-! ## FTC: `∫₀¹ e^{-τ u} du = (1 - e^{-τ})/τ` -/

private lemma DBounds_integral_expNeg {τ : ℝ} (hτ : τ ≠ 0) :
    (∫ u in (0 : ℝ)..1, Real.exp (-τ * u)) = (1 - Real.exp (-τ)) / τ := by
  have hderiv : ∀ u ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => -Real.exp (-τ * u) / τ) (Real.exp (-τ * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -τ * u) (-τ) u := by
      have := (hasDerivAt_id u).const_mul (-τ)
      simpa using this
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-τ * u)) (Real.exp (-τ * u) * (-τ)) u := h1.exp
    have h3 := h2.neg
    have h4 := h3.div_const τ
    refine h4.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun u => Real.exp (-τ * u)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

/-! ## `D(τ)` as the integral of a smooth, everywhere-nonnegative integrand -/

/-- `D(τ) = ∫₀¹ [-g(τ,u) - 1 + e^{-τu}] du`, an everywhere-continuous integrand
(no removable-singularity issues at `u = 0`). -/
private lemma DBounds_D_eq_integral {τ : ℝ} (hτ : τ ≠ 0) :
    (∫ u in (0 : ℝ)..1, (-Rqc.EulerMaclaurin.g τ u - 1 + Real.exp (-τ * u))) = EulerMaclaurin.D τ := by
  have hg_int : IntervalIntegrable (fun u => Rqc.EulerMaclaurin.g τ u) MeasureTheory.volume 0 1 :=
    (Rqc.EulerMaclaurin.contDiff_g τ (n := (0 : WithTop ℕ∞))).continuous.intervalIntegrable 0 1
  have hexp_int : IntervalIntegrable (fun u => Real.exp (-τ * u)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hconst_int : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hg_int' : IntervalIntegrable (fun u => -Rqc.EulerMaclaurin.g τ u) MeasureTheory.volume 0 1 :=
    hg_int.neg
  have hsum1 : IntervalIntegrable (fun u => -Rqc.EulerMaclaurin.g τ u + -1) MeasureTheory.volume 0 1 :=
    hg_int'.add hconst_int
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_add hsum1 hexp_int,
    intervalIntegral.integral_add hg_int' hconst_int, intervalIntegral.integral_neg,
    intervalIntegral.integral_const, DBounds_integral_expNeg hτ]
  simp only [sub_zero, smul_eq_mul, one_mul]
  unfold EulerMaclaurin.D
  ring

/-- The smooth integrand `k(u) = -g(τ,u) - 1 + e^{-τu}` is nonnegative on `[0,1]` for `τ > 0`. -/
private lemma DBounds_k_nonneg {τ : ℝ} (hτ : 0 < τ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ -Rqc.EulerMaclaurin.g τ u - 1 + Real.exp (-τ * u) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [Rqc.EulerMaclaurin.g_zero]
    linarith
  · rw [Rqc.EulerMaclaurin.g_of_ne hu0]
    have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have h1 : Real.exp (-τ * u) ≤ 1 := by
      have hle0 : -τ * u ≤ 0 := by nlinarith [mul_nonneg hτ.le hu.1]
      have := Real.exp_le_exp.mpr hle0
      simpa using this
    have h2 : (0:ℝ) ≤ 1 - u := by linarith [hu.2]
    have heq : -((Real.exp (-τ * u) - 1) / u) - 1 + Real.exp (-τ * u)
        = (1 - Real.exp (-τ * u)) * (1 - u) / u := by
      field_simp; ring
    rw [heq]
    exact div_nonneg (mul_nonneg (by linarith) h2) hupos.le

/-- `k(u) ≤ τ(1-u)` on `[0,1]`. -/
private lemma DBounds_k_le {τ : ℝ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    -Rqc.EulerMaclaurin.g τ u - 1 + Real.exp (-τ * u) ≤ τ * (1 - u) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [Rqc.EulerMaclaurin.g_zero]
  · rw [Rqc.EulerMaclaurin.g_of_ne hu0]
    have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have h1 : 1 - Real.exp (-τ * u) ≤ τ * u := by
      have := Real.add_one_le_exp (-τ * u)
      nlinarith [this]
    have h2 : (0:ℝ) ≤ 1 - u := by linarith [hu.2]
    have heq : -((Real.exp (-τ * u) - 1) / u) - 1 + Real.exp (-τ * u)
        = (1 - Real.exp (-τ * u)) * (1 - u) / u := by
      field_simp; ring
    rw [heq, div_le_iff₀ hupos]
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-! ## `D_nonneg` -/

theorem D_nonneg (τ : ℝ) (hτ : 0 < τ) : 0 ≤ EulerMaclaurin.D τ := by
  rw [← DBounds_D_eq_integral hτ.ne']
  exact intervalIntegral.integral_nonneg zero_le_one (fun u hu => DBounds_k_nonneg hτ hu)

/-- `D(τ) ≤ τ/2` for `τ > 0` (used only to get `D(0⁺) = 0`). -/
private lemma DBounds_D_le_half {τ : ℝ} (hτ : 0 < τ) : EulerMaclaurin.D τ ≤ τ / 2 := by
  rw [← DBounds_D_eq_integral hτ.ne']
  have hInt1 : IntervalIntegrable (fun u => -Rqc.EulerMaclaurin.g τ u - 1 + Real.exp (-τ * u))
      MeasureTheory.volume 0 1 := by
    have hg : Continuous (fun u => Rqc.EulerMaclaurin.g τ u) :=
      (Rqc.EulerMaclaurin.contDiff_g τ (n := (0 : WithTop ℕ∞))).continuous
    have hexp : Continuous (fun u : ℝ => Real.exp (-τ * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((hg.neg.sub continuous_const).add hexp).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun u : ℝ => τ * (1 - u)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hInt1 hInt2
    (fun u hu => DBounds_k_le hu)
  refine hmono.trans_eq ?_
  have hconst : (∫ u in (0 : ℝ)..1, τ * (1 - u)) = τ * ∫ u in (0 : ℝ)..1, (1 - u : ℝ) :=
    intervalIntegral.integral_const_mul τ _
  rw [hconst]
  have hval : (∫ u in (0 : ℝ)..1, (1 - u : ℝ)) = 1 / 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun u : ℝ => u) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2, integral_one, integral_id]
    norm_num
  rw [hval]; ring

/-! ## Derivative of `D` (needed only for `D ≤ log(1+τ)`) -/

/-- `∂/∂x [-(∫₀¹ g x u du)]|_{x=τ} = (1 - e^{-τ})/τ`, via differentiation under the integral. -/
private lemma DBounds_hasDerivAt_negIntegral {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ => -(∫ u in (0 : ℝ)..1, Rqc.EulerMaclaurin.g x u))
      ((1 - Real.exp (-τ)) / τ) τ := by
  have hs : Set.Ioi (0 : ℝ) ∈ nhds τ := isOpen_Ioi.mem_nhds hτ
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => Rqc.EulerMaclaurin.g x u) (F' := fun x u => -Real.exp (-x * u)) (x₀ := τ)
    (bound := fun _ : ℝ => (1 : ℝ)) hs
    (Filter.Eventually.of_forall fun x =>
      (Rqc.EulerMaclaurin.contDiff_g x (n := (0 : WithTop ℕ∞))).continuous.aestronglyMeasurable)
    ((Rqc.EulerMaclaurin.contDiff_g τ (n := (0 : WithTop ℕ∞))).continuous.intervalIntegrable 0 1)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu x hx => by
      have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (zero_le_one)] at hu
      have hx0 : (0:ℝ) < x := hx
      have hu0 : (0:ℝ) < u := hu'.1
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
      have h0 : -x * u ≤ 0 := by nlinarith [mul_nonneg hx0.le hu0.le]
      have hle := Real.exp_le_exp.mpr h0
      simpa using hle)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume 0 1)
    (Filter.Eventually.of_forall fun u _ x _ => DBounds_hasDerivAt_g u x)
  have hderiv := key.2
  have heq : (∫ u in (0 : ℝ)..1, -Real.exp (-τ * u)) = -((1 - Real.exp (-τ)) / τ) := by
    rw [intervalIntegral.integral_neg, DBounds_integral_expNeg hτ.ne']
  rw [heq] at hderiv
  exact (hderiv.neg).congr_deriv (by ring)

/-- `∂/∂x [(1 - e^{-x})/x]|_{x=τ} = (e^{-τ}·τ - (1-e^{-τ}))/τ²`. -/
private lemma DBounds_hasDerivAt_quotient {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 - Real.exp (-x)) / x)
      ((Real.exp (-τ) * τ - (1 - Real.exp (-τ))) / τ ^ 2) τ := by
  have hN : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-τ)) τ := by
    have := (Rqc.EulerMaclaurin.hasDerivAt_expneg τ).const_sub 1
    simpa using this
  have hD : HasDerivAt (fun x : ℝ => x) (1 : ℝ) τ := hasDerivAt_id τ
  exact (hN.div hD hτ).congr_deriv (by ring)

private lemma DBounds_hasDerivAt_D {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt EulerMaclaurin.D ((τ + Real.exp (-τ) - 1) / τ ^ 2) τ := by
  have hA := DBounds_hasDerivAt_negIntegral hτ
  have hC := DBounds_hasDerivAt_quotient hτ.ne'
  have hcomb := (hA.sub_const 1).add hC
  have heq : EulerMaclaurin.D = fun x : ℝ =>
      -(∫ u in (0 : ℝ)..1, Rqc.EulerMaclaurin.g x u) - 1 + (1 - Real.exp (-x)) / x := rfl
  rw [heq]
  refine hcomb.congr_deriv ?_
  have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ.ne'
  field_simp
  ring

private lemma DBounds_hasDerivAt_h {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) - EulerMaclaurin.D x)
      (1 / (1 + τ) - (τ + Real.exp (-τ) - 1) / τ ^ 2) τ := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) (1 : ℝ) τ := (hasDerivAt_id τ).const_add 1
  have h1ne : (1 : ℝ) + τ ≠ 0 := by positivity
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + τ)) τ := h1.log h1ne
  exact hlog.sub (DBounds_hasDerivAt_D hτ)

private lemma DBounds_h_deriv_nonneg {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ 1 / (1 + τ) - (τ + Real.exp (-τ) - 1) / τ ^ 2 := by
  have h1 : τ + 1 ≤ Real.exp τ := Real.add_one_le_exp τ
  have hτ2 : (0 : ℝ) < τ ^ 2 := by positivity
  have h1τ : (0 : ℝ) < 1 + τ := by positivity
  have hkey : (1 + τ) * Real.exp (-τ) ≤ 1 := by
    have h2 : (τ + 1) * Real.exp (-τ) ≤ Real.exp τ * Real.exp (-τ) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [h2, h3]
  have hnum : (0:ℝ) ≤ τ ^ 2 - (τ + Real.exp (-τ) - 1) * (1 + τ) := by nlinarith [hkey]
  have hden : (0:ℝ) < τ ^ 2 * (1 + τ) := by positivity
  have heq : 1 / (1 + τ) - (τ + Real.exp (-τ) - 1) / τ ^ 2
      = (τ ^ 2 - (τ + Real.exp (-τ) - 1) * (1 + τ)) / (τ ^ 2 * (1 + τ)) := by
    field_simp [hτ.ne', h1τ.ne']
  rw [heq]
  exact div_nonneg hnum hden.le

private lemma DBounds_h_mono :
    MonotoneOn (fun x : ℝ => Real.log (1 + x) - EulerMaclaurin.D x) (Set.Ioi (0 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (DBounds_hasDerivAt_h hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (DBounds_hasDerivAt_h hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(DBounds_hasDerivAt_h hx).deriv]
    exact DBounds_h_deriv_nonneg hx

private lemma DBounds_hlog_tendsto :
    Filter.Tendsto (fun x : ℝ => Real.log (1 + x)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have h1 : ContinuousAt (fun x : ℝ => (1 : ℝ) + x) 0 := (continuous_const.add continuous_id).continuousAt
  have h2 : (1 : ℝ) + (0:ℝ) ≠ 0 := by norm_num
  have hcont : ContinuousAt (fun x : ℝ => Real.log (1 + x)) 0 := (Real.continuousAt_log h2).comp h1
  have htend := hcont.tendsto
  simp only [add_zero, Real.log_one] at htend
  exact htend.mono_left nhdsWithin_le_nhds

private lemma DBounds_D_tendsto_zero :
    Filter.Tendsto EulerMaclaurin.D (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have hlow : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    tendsto_const_nhds
  have hhigh : Filter.Tendsto (fun x : ℝ => x / 2) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hc : Filter.Tendsto (fun x : ℝ => x / 2) (nhds (0 : ℝ)) (nhds (0 / 2)) :=
      (continuous_id.div_const 2).continuousAt
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx using D_nonneg x hx
  · filter_upwards [self_mem_nhdsWithin] with x hx using DBounds_D_le_half hx

theorem D_le_log (τ : ℝ) (hτ : 0 < τ) : EulerMaclaurin.D τ ≤ Real.log (1 + τ) := by
  have hlim : Filter.Tendsto (fun x : ℝ => Real.log (1 + x) - EulerMaclaurin.D x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have := DBounds_hlog_tendsto.sub DBounds_D_tendsto_zero
    simpa using this
  have hbound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (fun x : ℝ => Real.log (1 + x) - EulerMaclaurin.D x) s
        ≤ (fun x : ℝ => Real.log (1 + x) - EulerMaclaurin.D x) τ := by
    have hlt : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s < τ :=
      (eventually_lt_nhds hτ).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs1 hs2
    exact DBounds_h_mono hs2 hτ hs1.le
  have hfin := le_of_tendsto hlim hbound
  simp only at hfin
  linarith [hfin]

end Final
