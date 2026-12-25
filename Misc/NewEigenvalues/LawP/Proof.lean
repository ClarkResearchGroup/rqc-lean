import Mathlib
import Misc.NewEigenvalues.LawP.Statement

/-!
# The law of `P` and the Jacobi density: proofs

Proves the `Prop`s of `Misc/NewEigenvalues/LawP/Statement.lean`:

* `jacobiMass : JacobiMass`, `jacobiMarginal : JacobiMarginal` (direct integrals);
* `discMass : DiscMass`, `discMarginal : DiscMarginal` (Fubini, with
  `∫_{-a}^{a} (a² - y²)^{-1/2} dy = π` from the antiderivative `arcsin (y / a)`);
* `boxBound : BoxBound` (cases `max t ≤ 1/2` or not: the marginal of one coordinate, or the bound
  `discDensity ≤ √2 / (2π)` on the box);
* `gaussBound : GaussBound` (layer-cake representation `e^{-c} = ∫_{u ≥ c} e^{-u}`, Tonelli,
  `boxBound`, and `∫_0^∞ e^{-u} √u du = Γ(3/2) = √π / 2`).
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace NewEigenvalues

theorem jacobiMass : JacobiMass := by
  unfold JacobiMass
  have : ∀ l₁ : ℝ, ∫ l₂ in (0 : ℝ)..l₁, 6 * (l₁ - l₂) = 3 * l₁ ^ 2 := by
    intro l₁
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring
  simp only [this]
  simp [intervalIntegral.integral_const_mul]
  norm_num

theorem jacobiMarginal : JacobiMarginal := by
  intro l₁
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring

private lemma hasDeriv_arcsin_div {a y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioo (-a) a) :
    HasDerivAt (fun y => arcsin (y / a)) ((a ^ 2 - y ^ 2) ^ (-(1 / 2 : ℝ))) y := by
  obtain ⟨h1, h2⟩ := hy
  have hy1 : y / a ≠ -1 := by
    intro h; rw [div_eq_iff ha.ne'] at h; linarith
  have hy2 : y / a ≠ 1 := by
    intro h; rw [div_eq_iff ha.ne'] at h; linarith
  have h : HasDerivAt (fun y => arcsin (y / a)) (1 / √(1 - (y / a) ^ 2) * (1 / a)) y :=
    HasDerivAt.comp (h₂ := arcsin) y (hasDerivAt_arcsin (x := y / a) hy1 hy2)
      ((hasDerivAt_id y).div_const a)
  refine h.congr_deriv ?_
  symm
  have hpos : 0 < a ^ 2 - y ^ 2 := by nlinarith
  have : √(1 - (y / a) ^ 2) = √(a ^ 2 - y ^ 2) / a := by
    rw [show 1 - (y / a) ^ 2 = (a ^ 2 - y ^ 2) / a ^ 2 by field_simp,
      Real.sqrt_div hpos.le, Real.sqrt_sq ha.le]
  rw [this, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have : 0 < √(a ^ 2 - y ^ 2) := Real.sqrt_pos.2 hpos
  simp
  field_simp

lemma intervalIntegrable_sqrt {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun y : ℝ => (a ^ 2 - y ^ 2) ^ (-(1 / 2 : ℝ))) volume (-a) a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun y => arcsin (y / a)) ?_ (fun y hy => hasDeriv_arcsin_div ha hy) ?_
  · exact (Real.continuous_arcsin.comp (continuous_id.div_const a)).continuousOn
  · intro y hy
    exact Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) _

lemma integral_sqrt {a : ℝ} (ha : 0 < a) :
    ∫ y in (-a)..a, (a ^ 2 - y ^ 2) ^ (-(1 / 2 : ℝ)) = π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (f := fun y => arcsin (y / a))
    ((Real.continuous_arcsin.comp (continuous_id.div_const a)).continuousOn)
    (fun y hy => hasDeriv_arcsin_div ha hy) (intervalIntegrable_sqrt ha)]
  simp [neg_div, div_self ha.ne']


lemma measurable_discDensity : Measurable discDensity := by
  unfold discDensity
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) ?_ measurable_const
  fun_prop

lemma discDensity_nonneg (ξ : ℝ × ℝ) : 0 ≤ discDensity ξ := by
  unfold discDensity
  split_ifs
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

lemma discDensity_swap (ξ : ℝ × ℝ) : discDensity ξ.swap = discDensity ξ := by
  unfold discDensity
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (ξ.2 ^ 2)]
  rw [show 1 - ξ.2 ^ 2 - ξ.1 ^ 2 = 1 - ξ.1 ^ 2 - ξ.2 ^ 2 by ring]

private lemma disc_slice {x : ℝ} (hx : |x| < 1) :
    (fun y => discDensity (x, y)) = Set.indicator (Set.Ioo (-√(1 - x ^ 2)) (√(1 - x ^ 2)))
      (fun y => 1 / (2 * π) * ((√(1 - x ^ 2)) ^ 2 - y ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have hx2 : x ^ 2 < 1 := by simpa using sq_lt_one_iff_abs_lt_one x |>.2 hx
  have ha : (√(1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  funext y
  unfold discDensity
  have key : x ^ 2 + y ^ 2 < 1 ↔ y ∈ Set.Ioo (-√(1 - x ^ 2)) (√(1 - x ^ 2)) := by
    rw [Set.mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg _), sq_abs]
    constructor <;> intro h <;> linarith
  by_cases h : x ^ 2 + y ^ 2 < 1
  · simp only [h, ↓reduceIte]
    rw [Set.indicator_of_mem (key.1 h)]
    rw [ha]
  · simp only [h, ↓reduceIte]
    rw [Set.indicator_of_notMem (fun hh => h (key.2 hh))]

lemma disc_slice_integrable (x : ℝ) : Integrable (fun y => discDensity (x, y)) := by
  by_cases hx : |x| < 1
  · rw [disc_slice hx]
    have ha : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 (by
      have := sq_lt_one_iff_abs_lt_one x |>.2 hx; linarith)
    rw [integrable_indicator_iff measurableSet_Ioo]
    have := (intervalIntegrable_sqrt ha).const_mul (1 / (2 * π))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at this
    exact this.mono_set Set.Ioo_subset_Ioc_self
  · have : (fun y => discDensity (x, y)) = fun _ => 0 := by
      funext y
      unfold discDensity
      have : 1 ≤ x ^ 2 := by
        by_contra h; exact hx ((sq_lt_one_iff_abs_lt_one x).1 (by linarith))
      have hn : ¬ (x ^ 2 + y ^ 2 < 1) := by nlinarith [sq_nonneg y]
      simp only [hn, ↓reduceIte]
    rw [this]; exact integrable_zero _ _ _

lemma disc_slice_integral (x : ℝ) :
    ∫ y, discDensity (x, y) = Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => (1 / 2 : ℝ)) x := by
  by_cases hx : |x| < 1
  · have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 hx
    rw [Set.indicator_of_mem hx', disc_slice hx]
    have ha : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 (by
      have := sq_lt_one_iff_abs_lt_one x |>.2 hx; linarith)
    rw [integral_indicator measurableSet_Ioo, integral_const_mul,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      integral_sqrt ha]
    field_simp
  · have hx' : x ∉ Set.Ioo (-1 : ℝ) 1 := fun h => hx (abs_lt.2 h)
    rw [Set.indicator_of_notMem hx']
    have : (fun y => discDensity (x, y)) = fun _ => 0 := by
      funext y
      unfold discDensity
      have : 1 ≤ x ^ 2 := by
        by_contra h; exact hx ((sq_lt_one_iff_abs_lt_one x).1 (by linarith))
      have hn : ¬ (x ^ 2 + y ^ 2 < 1) := by nlinarith [sq_nonneg y]
      simp only [hn, ↓reduceIte]
    rw [this]; simp

lemma integrable_disc : Integrable discDensity := by
  have hm : AEStronglyMeasurable discDensity ((volume : Measure ℝ).prod volume) :=
    measurable_discDensity.aestronglyMeasurable
  rw [Measure.volume_eq_prod]
  refine (integrable_prod_iff hm).2 ⟨Filter.Eventually.of_forall disc_slice_integrable, ?_⟩
  have : (fun x => ∫ y, ‖discDensity (x, y)‖) =
      Set.indicator (Set.Ioo (-1 : ℝ) 1) (fun _ => (1 / 2 : ℝ)) := by
    funext x
    rw [← disc_slice_integral x]
    congr 1; funext y
    exact Real.norm_of_nonneg (discDensity_nonneg _)
  rw [this, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by simp)

theorem discMass : DiscMass := by
  unfold DiscMass
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact integrable_disc)]
  simp only [disc_slice_integral]
  rw [integral_indicator measurableSet_Ioo]
  simp
  norm_num

lemma disc_marginal_fst (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) :
    ∫ ξ, discDensity ξ * g ξ.1 = ∫ t in (-1 : ℝ)..1, g t / 2 := by
  have hint : Integrable (fun ξ : ℝ × ℝ => discDensity ξ * g ξ.1) := by
    refine integrable_disc.mul_bdd (c := C) (hg.comp measurable_fst).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ξ => by simpa using hC ξ.1
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  simp only [integral_mul_const, disc_slice_integral]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1; funext x
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · simp [Set.indicator_of_mem hx]; ring
  · simp [Set.indicator_of_notMem hx]


lemma disc_marginal_snd (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ t, |g t| ≤ C) :
    ∫ ξ, discDensity ξ * g ξ.2 = ∫ t in (-1 : ℝ)..1, g t / 2 := by
  rw [← disc_marginal_fst g hg C hC]
  calc ∫ ξ, discDensity ξ * g ξ.2 = ∫ ξ : ℝ × ℝ, (fun ζ : ℝ × ℝ => discDensity ζ * g ζ.1) ξ.swap := by
        congr 1; funext ξ
        simp only [discDensity_swap]; rfl
    _ = _ := integral_prod_swap (fun ζ : ℝ × ℝ => discDensity ζ * g ζ.1)

theorem discMarginal : DiscMarginal := by
  intro g hg ⟨C, hC⟩
  exact ⟨disc_marginal_fst g hg C hC, disc_marginal_snd g hg C hC⟩

private lemma int_indicator_le {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, (Set.Icc (-t) t).indicator (fun _ => (1 : ℝ)) x / 2 ≤ min 1 t := by
  have h1 : ∀ x, (Set.Icc (-t) t).indicator (fun _ => (1 : ℝ)) x / 2 =
      (Set.Icc (-t) t).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x; by_cases hx : x ∈ Set.Icc (-t) t <;> simp [hx]
  simp only [h1]
  rw [intervalIntegral.integral_of_le (by norm_num),
    setIntegral_indicator measurableSet_Icc, setIntegral_const]
  simp only [smul_eq_mul]
  have hv : (volume : Measure ℝ).real (Set.Ioc (-1 : ℝ) 1 ∩ Set.Icc (-t) t) ≤ 2 ∧
      (volume : Measure ℝ).real (Set.Ioc (-1 : ℝ) 1 ∩ Set.Icc (-t) t) ≤ 2 * t := by
    constructor
    · calc _ ≤ (volume : Measure ℝ).real (Set.Ioc (-1 : ℝ) 1) :=
            measureReal_mono Set.inter_subset_left (by simp)
        _ = 2 := by simp [measureReal_def]; norm_num
    · calc _ ≤ (volume : Measure ℝ).real (Set.Icc (-t) t) :=
            measureReal_mono Set.inter_subset_right (by simp)
        _ = 2 * t := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  rw [le_min_iff]
  constructor <;> nlinarith [hv.1, hv.2]

private lemma setInt_fst_le {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in {ξ : ℝ × ℝ | |ξ.1| ≤ t}, discDensity ξ ≤ min 1 t := by
  have hS : MeasurableSet {ξ : ℝ × ℝ | |ξ.1| ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hS]
  have : {ξ : ℝ × ℝ | |ξ.1| ≤ t}.indicator discDensity =
      fun ξ => discDensity ξ * (Set.Icc (-t) t).indicator (fun _ => (1 : ℝ)) ξ.1 := by
    funext ξ
    by_cases h : |ξ.1| ≤ t
    · have h' : ξ.1 ∈ Set.Icc (-t) t := abs_le.1 h
      simp [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ × ℝ | |ξ.1| ≤ t} from h), h']
    · have h' : ξ.1 ∉ Set.Icc (-t) t := fun hh => h (abs_le.2 hh)
      simp [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ × ℝ | |ξ.1| ≤ t} from h), h']
  rw [this, disc_marginal_fst _ (measurable_const.indicator measurableSet_Icc) 1 (by
    intro x; by_cases hx : x ∈ Set.Icc (-t) t <;> simp [hx])]
  exact int_indicator_le ht

private lemma setInt_snd_le {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in {ξ : ℝ × ℝ | |ξ.2| ≤ t}, discDensity ξ ≤ min 1 t := by
  have hS : MeasurableSet {ξ : ℝ × ℝ | |ξ.2| ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hS]
  have : {ξ : ℝ × ℝ | |ξ.2| ≤ t}.indicator discDensity =
      fun ξ => discDensity ξ * (Set.Icc (-t) t).indicator (fun _ => (1 : ℝ)) ξ.2 := by
    funext ξ
    by_cases h : |ξ.2| ≤ t
    · have h' : ξ.2 ∈ Set.Icc (-t) t := abs_le.1 h
      simp [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ × ℝ | |ξ.2| ≤ t} from h), h']
    · have h' : ξ.2 ∉ Set.Icc (-t) t := fun hh => h (abs_le.2 hh)
      simp [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ × ℝ | |ξ.2| ≤ t} from h), h']
  rw [this, disc_marginal_snd _ (measurable_const.indicator measurableSet_Icc) 1 (by
    intro x; by_cases hx : x ∈ Set.Icc (-t) t <;> simp [hx])]
  exact int_indicator_le ht



private lemma disc_le_const {ξ : ℝ × ℝ} (h1 : |ξ.1| ≤ 1 / 2) (h2 : |ξ.2| ≤ 1 / 2) :
    discDensity ξ ≤ 1 / (2 * π) * √2 := by
  unfold discDensity
  have e1 : ξ.1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg ξ.1, sq_abs ξ.1]
  have e2 : ξ.2 ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg ξ.2, sq_abs ξ.2]
  have hc : ξ.1 ^ 2 + ξ.2 ^ 2 < 1 := by linarith
  simp only [hc, ↓reduceIte]
  gcongr
  have hw : 1 / 2 ≤ 1 - ξ.1 ^ 2 - ξ.2 ^ 2 := by linarith
  have hpos : 0 < √(1 - ξ.1 ^ 2 - ξ.2 ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ hpos]
  have : √(1 - ξ.1 ^ 2 - ξ.2 ^ 2) * √2 = √((1 - ξ.1 ^ 2 - ξ.2 ^ 2) * 2) :=
    (Real.sqrt_mul (by linarith) 2).symm
  rw [mul_comm, this]
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

private lemma box_small {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₁' : t₁ ≤ 1 / 2) (h₂' : t₂ ≤ 1 / 2) :
    ∫ ξ in {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂}, discDensity ξ ≤ 2 * t₁ * t₂ := by
  have hS : {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂} = Set.Icc (-t₁) t₁ ×ˢ Set.Icc (-t₂) t₂ := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hmeas : MeasurableSet {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂} := by
    rw [hS]; exact measurableSet_Icc.prod measurableSet_Icc
  have hvol : (volume : Measure (ℝ × ℝ)).real {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂} = 4 * t₁ * t₂ := by
    rw [hS, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod]
    simp only [Real.volume_Icc, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  calc ∫ ξ in {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂}, discDensity ξ
      ≤ ∫ ξ in {ξ : ℝ × ℝ | |ξ.1| ≤ t₁ ∧ |ξ.2| ≤ t₂}, 1 / (2 * π) * √2 := by
        refine setIntegral_mono_on integrable_disc.integrableOn ?_ hmeas ?_
        · rw [hS]
          refine integrableOn_const ?_
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_ne_top (by simp) (by simp)
        · intro ξ hξ
          exact disc_le_const (hξ.1.trans h₁') (hξ.2.trans h₂')
    _ = 4 * t₁ * t₂ * (1 / (2 * π) * √2) := by
        rw [setIntegral_const, hvol]; rfl
    _ ≤ 2 * t₁ * t₂ := by
        have h2 : √2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hpi := Real.pi_gt_three
        have hp : 0 ≤ t₁ * t₂ := mul_nonneg h₁ h₂
        have : 4 * (1 / (2 * π) * √2) ≤ 2 := by
          rw [show 4 * (1 / (2 * π) * √2) = 2 * √2 / π by field_simp; ring, div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith

theorem boxBound : BoxBound := by
  intro t₁ t₂ h₁ h₂
  by_cases c1 : 1 / 2 ≤ t₁
  · have hm : 1 ≤ 2 * min 1 t₁ := by
      have : 1 / 2 ≤ min 1 t₁ := le_min (by norm_num) c1
      linarith
    calc _ ≤ ∫ ξ in {ξ : ℝ × ℝ | |ξ.2| ≤ t₂}, discDensity ξ :=
          setIntegral_mono_set integrable_disc.integrableOn
            (Filter.Eventually.of_forall discDensity_nonneg)
            (Filter.Eventually.of_forall fun ξ hξ => hξ.2)
      _ ≤ min 1 t₂ := setInt_snd_le h₂
      _ ≤ 2 * min 1 t₁ * min 1 t₂ := by
          have : 0 ≤ min 1 t₂ := le_min (by norm_num) h₂
          nlinarith
  by_cases c2 : 1 / 2 ≤ t₂
  · have hm : 1 ≤ 2 * min 1 t₂ := by
      have : 1 / 2 ≤ min 1 t₂ := le_min (by norm_num) c2
      linarith
    calc _ ≤ ∫ ξ in {ξ : ℝ × ℝ | |ξ.1| ≤ t₁}, discDensity ξ :=
          setIntegral_mono_set integrable_disc.integrableOn
            (Filter.Eventually.of_forall discDensity_nonneg)
            (Filter.Eventually.of_forall fun ξ hξ => hξ.1)
      _ ≤ min 1 t₁ := setInt_fst_le h₁
      _ ≤ 2 * min 1 t₁ * min 1 t₂ := by
          have : 0 ≤ min 1 t₁ := le_min (by norm_num) h₁
          nlinarith
  rw [not_le] at c1 c2
  rw [min_eq_right (by linarith), min_eq_right (by linarith)]
  exact box_small h₁ h₂ c1.le c2.le


/-- gaussLayer function -/
def gaussLayer (a u : ℝ) : ℝ≥0∞ := if a ≤ u then ENNReal.ofReal (exp (-u)) else 0

lemma measurable_gaussLayer : Measurable (fun p : ℝ × ℝ => gaussLayer p.1 p.2) := by
  unfold gaussLayer
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (by fun_prop) measurable_const

lemma gaussLayer_le (a u : ℝ) : gaussLayer a u ≤ ENNReal.ofReal (exp (-u)) := by
  unfold gaussLayer; split_ifs <;> simp

lemma lintegral_layer {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ u in Set.Ici (0 : ℝ), gaussLayer c u = ENNReal.ofReal (exp (-c)) := by
  have h : ∀ u, gaussLayer c u = (Set.Ici c).indicator (fun u => ENNReal.ofReal (exp (-u))) u := by
    intro u; unfold gaussLayer; by_cases h : c ≤ u <;> simp [h]
  simp only [h]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.Ici_inter_Ici, max_eq_left hc]
  have hi : IntegrableOn (fun u : ℝ => exp (-u)) (Set.Ici c) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; simpa using exp_neg_integrableOn_Ioi c zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun u => (exp_pos _).le),
    integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]


def tfun (A u : ℝ) : ℝ := if A = 0 then 1 else √(u / A)

def qfun (A u : ℝ) : ℝ := min 1 (tfun A u)

lemma qfun_nonneg (A u : ℝ) : 0 ≤ qfun A u := by
  unfold qfun tfun; apply le_min (by norm_num); split_ifs <;> positivity

lemma qfun_le_one (A u : ℝ) : qfun A u ≤ 1 := min_le_left _ _

lemma measurable_qfun (A : ℝ) : Measurable (qfun A) := by
  unfold qfun tfun
  by_cases h : A = 0
  · simp [h]
  · simp only [h, ite_false]; fun_prop

lemma lintegral_exp_sqrt :
    ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (exp (-u) * √u) = ENNReal.ofReal (√π / 2) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hi := Real.GammaIntegral_convergent (show (0 : ℝ) < 3 / 2 by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ ?_]
  · congr 1
    have := Real.Gamma_eq_integral (show (0 : ℝ) < 3 / 2 by norm_num)
    have h2 : Real.Gamma (3 / 2) = √π / 2 := by
      have := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at this
      rw [this]; ring
    rw [← h2, this]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.sqrt_eq_rpow]
    norm_num
  · refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.sqrt_eq_rpow]; norm_num
  · exact Filter.Eventually.of_forall fun x => by positivity


lemma mfun_nonneg (A : ℝ) : 0 ≤ mfun A := by
  unfold mfun
  split_ifs
  · norm_num
  · exact le_min (by norm_num) (by positivity)

lemma lintegral_q_le {A : ℝ} (hA : 0 ≤ A) :
    ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun A u)
      ≤ ENNReal.ofReal (mfun A) := by
  have h1 : ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun A u)
      ≤ ENNReal.ofReal 1 := by
    calc _ ≤ ∫⁻ u in Set.Ici (0 : ℝ), gaussLayer 0 u := by
          refine setLIntegral_mono' measurableSet_Ici fun u hu => ?_
          have : gaussLayer 0 u = ENNReal.ofReal (exp (-u)) := by
            unfold gaussLayer; simp only [Set.mem_Ici.1 hu, ↓reduceIte]
          rw [this]
          calc _ ≤ ENNReal.ofReal (exp (-u)) * ENNReal.ofReal 1 :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (qfun_le_one _ _))
            _ = _ := by simp
      _ = _ := by rw [lintegral_layer le_rfl]; simp
  rcases hA.eq_or_lt with h0 | hpos
  · subst h0
    have : mfun 0 = 1 := by simp [mfun]
    rw [this]; exact h1
  · have hm : mfun A = min 1 (√π / (2 * √A)) := by
      unfold mfun; simp only [hpos.ne', ↓reduceIte]
    have hsA : 0 < √A := Real.sqrt_pos.2 hpos
    have h2 : ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun A u)
        ≤ ENNReal.ofReal (√π / (2 * √A)) := by
      calc _ ≤ ∫⁻ u in Set.Ici (0 : ℝ),
            ENNReal.ofReal (1 / √A) * ENNReal.ofReal (exp (-u) * √u) := by
            refine setLIntegral_mono' measurableSet_Ici fun u hu => ?_
            rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hq : qfun A u ≤ √u / √A := by
              calc qfun A u ≤ tfun A u := min_le_right _ _
                _ = √u / √A := by
                    unfold tfun; simp only [hpos.ne', ↓reduceIte]; rw [Real.sqrt_div hu]
            calc exp (-u) * qfun A u ≤ exp (-u) * (√u / √A) :=
                  mul_le_mul_of_nonneg_left hq (exp_pos _).le
              _ = _ := by ring
        _ = ENNReal.ofReal (1 / √A) * ENNReal.ofReal (√π / 2) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_sqrt]
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
    rw [hm, ENNReal.ofReal_min]
    exact le_min h1 h2


def wt (ξ : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (discDensity ξ)

lemma measurable_wt : Measurable wt := measurable_discDensity.ennreal_ofReal

lemma measurable_gaussLayer_left (a : ℝ) : Measurable (fun u => gaussLayer a u) :=
  measurable_gaussLayer.comp (measurable_const.prodMk measurable_id)

lemma lint_mul' {F G : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ u in Set.Ici (0 : ℝ), ∫⁻ v in Set.Ici (0 : ℝ), F u * G v =
      (∫⁻ u in Set.Ici (0 : ℝ), F u) * ∫⁻ v in Set.Ici (0 : ℝ), G v := by
  simp_rw [lintegral_const_mul _ hG]
  rw [lintegral_mul_const _ hF]

lemma pointwise_layer {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ξ : ℝ × ℝ) :
    ENNReal.ofReal (discDensity ξ * exp (-A * ξ.1 ^ 2 - B * ξ.2 ^ 2)) =
      ∫⁻ u in Set.Ici (0 : ℝ), ∫⁻ v in Set.Ici (0 : ℝ),
        wt ξ * (gaussLayer (A * ξ.1 ^ 2) u * gaussLayer (B * ξ.2 ^ 2) v) := by
  have e : ∀ u v, wt ξ * (gaussLayer (A * ξ.1 ^ 2) u * gaussLayer (B * ξ.2 ^ 2) v) =
      (wt ξ * gaussLayer (A * ξ.1 ^ 2) u) * gaussLayer (B * ξ.2 ^ 2) v := fun u v => by ring
  simp_rw [e]
  rw [lint_mul' ((measurable_gaussLayer_left _).const_mul _) (measurable_gaussLayer_left _),
    lintegral_const_mul _ (measurable_gaussLayer_left _),
    lintegral_layer (by positivity), lintegral_layer (by positivity),
    ENNReal.ofReal_mul (discDensity_nonneg ξ), wt, mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 3
  rw [← Real.exp_add]; congr 1; ring

lemma abs_le_tfun {A u x : ℝ} (hA : 0 ≤ A) (hx : x ^ 2 < 1) (h : A * x ^ 2 ≤ u) :
    |x| ≤ tfun A u := by
  unfold tfun
  split_ifs with h0
  · exact (sq_le_one_iff_abs_le_one x).1 hx.le
  · apply Real.abs_le_sqrt
    have : 0 < A := lt_of_le_of_ne hA (Ne.symm h0)
    rw [le_div_iff₀ this]; linarith

lemma inner_bound {A B u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫⁻ ξ, wt ξ * (gaussLayer (A * ξ.1 ^ 2) u * gaussLayer (B * ξ.2 ^ 2) v) ≤
      ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (exp (-v)) *
        ENNReal.ofReal (2 * qfun A u * qfun B v) := by
  have ht1 : 0 ≤ tfun A u := by unfold tfun; split_ifs <;> positivity
  have ht2 : 0 ≤ tfun B v := by unfold tfun; split_ifs <;> positivity
  set K : ℝ≥0∞ := ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (exp (-v)) with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set S : Set (ℝ × ℝ) := {ξ | |ξ.1| ≤ tfun A u ∧ |ξ.2| ≤ tfun B v} with hS
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {ξ : ℝ × ℝ | |ξ.1| ≤ tfun A u} :=
      measurableSet_le (by fun_prop) measurable_const
    have h2 : MeasurableSet {ξ : ℝ × ℝ | |ξ.2| ≤ tfun B v} :=
      measurableSet_le (by fun_prop) measurable_const
    exact h1.inter h2
  have pt : ∀ ξ : ℝ × ℝ, wt ξ * (gaussLayer (A * ξ.1 ^ 2) u * gaussLayer (B * ξ.2 ^ 2) v) ≤
      K * S.indicator wt ξ := by
    intro ξ
    by_cases hb : ξ ∈ S
    · rw [Set.indicator_of_mem hb, mul_comm K]
      exact mul_le_mul' le_rfl (mul_le_mul' (gaussLayer_le _ _) (gaussLayer_le _ _))
    · rw [Set.indicator_of_notMem hb, mul_zero]
      refine le_of_eq ?_
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h2
      have hd : 0 < discDensity ξ := by
        by_contra hle
        exact h1 (by unfold wt; rw [ENNReal.ofReal_eq_zero]; exact not_lt.1 hle)
      have hlt : ξ.1 ^ 2 + ξ.2 ^ 2 < 1 := by
        by_contra hge
        unfold discDensity at hd
        simp only [hge, ↓reduceIte] at hd
        exact lt_irrefl _ hd
      have l1 : A * ξ.1 ^ 2 ≤ u := by
        by_contra hh; apply h2; unfold gaussLayer; simp only [hh, ↓reduceIte]
      have l2 : B * ξ.2 ^ 2 ≤ v := by
        by_contra hh; apply h3; unfold gaussLayer; simp only [hh, ↓reduceIte]
      exact hb ⟨abs_le_tfun hA (by nlinarith [sq_nonneg ξ.2]) l1,
        abs_le_tfun hB (by nlinarith [sq_nonneg ξ.1]) l2⟩
  calc ∫⁻ ξ, wt ξ * (gaussLayer (A * ξ.1 ^ 2) u * gaussLayer (B * ξ.2 ^ 2) v)
      ≤ ∫⁻ ξ, K * S.indicator wt ξ := lintegral_mono pt
    _ = K * ∫⁻ ξ in S, wt ξ := by
        rw [lintegral_const_mul' _ _ hKtop, lintegral_indicator hSm]
    _ = K * ENNReal.ofReal (∫ ξ in S, discDensity ξ) := by
        rw [ofReal_integral_eq_lintegral_ofReal integrable_disc.integrableOn
          (Filter.Eventually.of_forall discDensity_nonneg)]
        rfl
    _ ≤ K * ENNReal.ofReal (2 * qfun A u * qfun B v) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (boxBound _ _ ht1 ht2))


theorem gaussBound : GaussBound := by
  intro A B hA hB
  have hnn : 0 ≤ᵐ[volume] fun ξ : ℝ × ℝ => discDensity ξ * exp (-A * ξ.1 ^ 2 - B * ξ.2 ^ 2) :=
    Filter.Eventually.of_forall fun ξ => mul_nonneg (discDensity_nonneg ξ) (exp_pos _).le
  have hmeas : Measurable fun ξ : ℝ × ℝ => discDensity ξ * exp (-A * ξ.1 ^ 2 - B * ξ.2 ^ 2) :=
    measurable_discDensity.mul (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (by norm_num) (mfun_nonneg A)) (mfun_nonneg B)) ?_
  let H : ℝ × ℝ → ℝ → ℝ → ℝ≥0∞ := fun ξ u v =>
    wt ξ * (gaussLayer (A * ξ.1 ^ 2) u * gaussLayer (B * ξ.2 ^ 2) v)
  have hH : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => H p.1.1 p.1.2 p.2 := by
    have l1 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => gaussLayer (A * p.1.1.1 ^ 2) p.1.2 :=
      measurable_gaussLayer.comp ((by fun_prop : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        A * p.1.1.1 ^ 2).prodMk (by fun_prop))
    have l2 : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => gaussLayer (B * p.1.1.2 ^ 2) p.2 :=
      measurable_gaussLayer.comp ((by fun_prop : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        B * p.1.1.2 ^ 2).prodMk (by fun_prop))
    exact (measurable_wt.comp (by fun_prop : Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1)).mul
      (l1.mul l2)
  have hH1 : Measurable fun q : (ℝ × ℝ) × ℝ => ∫⁻ v in Set.Ici (0 : ℝ), H q.1 q.2 v :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ))) hH
  calc ∫⁻ ξ, ENNReal.ofReal (discDensity ξ * exp (-A * ξ.1 ^ 2 - B * ξ.2 ^ 2))
      = ∫⁻ ξ : ℝ × ℝ, ∫⁻ u in Set.Ici (0 : ℝ), ∫⁻ v in Set.Ici (0 : ℝ), H ξ u v :=
        lintegral_congr fun ξ => pointwise_layer hA hB ξ
    _ = ∫⁻ u in Set.Ici (0 : ℝ), ∫⁻ ξ : ℝ × ℝ, ∫⁻ v in Set.Ici (0 : ℝ), H ξ u v :=
        lintegral_lintegral_swap hH1.aemeasurable
    _ = ∫⁻ u in Set.Ici (0 : ℝ), ∫⁻ v in Set.Ici (0 : ℝ), ∫⁻ ξ : ℝ × ℝ, H ξ u v := by
        refine lintegral_congr fun u => ?_
        exact lintegral_lintegral_swap
          ((hH.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ =>
            ((q.1, u), q.2))).aemeasurable)
    _ ≤ ∫⁻ u in Set.Ici (0 : ℝ), ∫⁻ v in Set.Ici (0 : ℝ),
          ENNReal.ofReal 2 * (ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun A u)) *
            (ENNReal.ofReal (exp (-v)) * ENNReal.ofReal (qfun B v)) := by
        refine setLIntegral_mono' measurableSet_Ici fun u _ => ?_
        refine setLIntegral_mono' measurableSet_Ici fun v _ => ?_
        refine (inner_bound hA hB).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by have := qfun_nonneg A u; positivity),
          ENNReal.ofReal_mul (by norm_num)]
        ring
    _ = ENNReal.ofReal 2 * (∫⁻ u in Set.Ici (0 : ℝ),
          ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun A u)) *
          ∫⁻ v in Set.Ici (0 : ℝ), ENNReal.ofReal (exp (-v)) * ENNReal.ofReal (qfun B v) := by
        have mA : Measurable fun u => ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun A u) :=
          (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (exp (-u))).mul
            (measurable_qfun A).ennreal_ofReal
        have mB : Measurable fun u => ENNReal.ofReal (exp (-u)) * ENNReal.ofReal (qfun B u) :=
          (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (exp (-u))).mul
            (measurable_qfun B).ennreal_ofReal
        rw [lint_mul' (F := fun u => ENNReal.ofReal 2 * (ENNReal.ofReal (exp (-u)) *
          ENNReal.ofReal (qfun A u))) (G := fun v => ENNReal.ofReal (exp (-v)) *
          ENNReal.ofReal (qfun B v)) (mA.const_mul _) mB, lintegral_const_mul _ mA]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (mfun A) * ENNReal.ofReal (mfun B) :=
        mul_le_mul' (mul_le_mul' le_rfl (lintegral_q_le hA)) (lintegral_q_le hB)
    _ = ENNReal.ofReal (2 * mfun A * mfun B) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by
          have := mfun_nonneg A; positivity)]

end NewEigenvalues
