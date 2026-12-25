import Mathlib
import Misc.NewEigenvalues.Beta.Statement

/-!
# Beta moment and characteristic function of the `[t,t]` law: proofs

Proves the statements of `Misc/NewEigenvalues/Beta/Statement.lean`:

* `betaMoment : BetaMoment`
* `ballRadialLaw : BallRadialLaw`, `ballMoment : BallMoment`, `ballTotalMass : BallTotalMass`
* `charFunRadial : CharFunRadial`, `charFunLimit : CharFunLimit`
* `charFun3D : CharFun3D`: the layer-cake identity `1 - |w| = ∫₀¹ 1[|w| < s] ds`, slicing of the
  ball `|w| < s` by the hyperplanes `w₀ = x` (disks of area `π (s² - x²)`), a reflection that
  puts `k` on the first axis, and symmetry for the sine part.
-/

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace NewEigenvalues

theorem betaMoment : BetaMoment := by
  intro t ht
  have h1 : ∫ r in (0 : ℝ)..1, r ^ (t + 2) = 1 / (t + 3) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have : t + 2 + 1 = t + 3 := by ring
    rw [this, Real.zero_rpow (by linarith)]; simp
  have h2 : ∫ r in (0 : ℝ)..1, r ^ (t + 3) = 1 / (t + 4) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have : t + 3 + 1 = t + 4 := by ring
    rw [this, Real.zero_rpow (by linarith)]; simp
  have hi : ∀ s : ℝ, -1 < s → IntervalIntegrable (fun r : ℝ => r ^ s) volume 0 1 :=
    fun s hs => intervalIntegral.intervalIntegrable_rpow' hs
  have e : ∀ r : ℝ, 0 ≤ r → 12 * r ^ (t + 2) * (1 - r) = 12 * r ^ (t + 2) - 12 * r ^ (t + 3) := by
    intro r hr
    have : r ^ (t + 3) = r ^ (t + 2) * r := by
      rw [show t + 3 = (t + 2) + 1 by ring, rpow_add_one' hr (by linarith)]
    rw [this]; ring
  have : ∫ r in (0 : ℝ)..1, 12 * r ^ (t + 2) * (1 - r)
      = ∫ r in (0 : ℝ)..1, (12 * r ^ (t + 2) - 12 * r ^ (t + 3)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    exact e r hr.1
  rw [this, intervalIntegral.integral_sub ((hi _ (by linarith)).const_mul 12)
    ((hi _ (by linarith)).const_mul 12), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, h2]
  have h3 : t + 3 ≠ 0 := by linarith
  have h4 : t + 4 ≠ 0 := by linarith
  field_simp
  ring

theorem ballRadialLaw : BallRadialLaw := by
  intro g
  set h : ℝ → ℝ := fun r => 3 / π * (1 - r) * g r with hh
  have step1 : ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ballDensity w * g ‖w‖
      = ∫ w : EuclideanSpace ℝ (Fin 3), (Iio (1 : ℝ)).indicator h ‖w‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    ext w
    by_cases hw : ‖w‖ < 1
    · simp [Set.indicator, hw, ballDensity, hh]
    · simp [Set.indicator, hw]
  rw [step1, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))]
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp
    positivity
  have hr : ∀ y : ℝ, y ^ (3 - 1) • (Iio (1 : ℝ)).indicator h y
      = (Iio (1 : ℝ)).indicator (fun y => y ^ 2 * h y) y := by
    intro y
    by_cases hy : y < 1 <;> simp [Set.indicator, hy]
  simp only [finrank_euclideanSpace, Fintype.card_fin, hr, hv]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
  simp only [hh]
  have : π ≠ 0 := pi_ne_zero
  field_simp
  ring

theorem ballMoment : BallMoment := by
  intro t ht
  have := ballRadialLaw (fun r => r ^ t)
  rw [this, ← betaMoment t ht, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
  have hr0 : 0 < r := hr.1
  rw [show (12 * r ^ 2 * (1 - r) * r ^ t) = 12 * (r ^ 2 * r ^ t) * (1 - r) by ring,
    ← Real.rpow_natCast, ← Real.rpow_add hr0]
  norm_num
  left; rw [add_comm]

theorem ballTotalMass : BallTotalMass := by
  have := ballMoment 0 (by norm_num)
  simp only [Real.rpow_zero, mul_one] at this
  unfold BallTotalMass
  rw [this]; norm_num

private lemma charFun_integrand (κ r : ℝ) (hκ : κ ≠ 0) :
    12 * r ^ 2 * (1 - r) * (sin (κ * r) / (κ * r)) = 12 / κ * (r * (1 - r) * sin (κ * r)) := by
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

theorem charFunRadial : CharFunRadial := by
  intro κ hκ
  simp_rw [charFun_integrand κ _ hκ]
  rw [intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ := fun r =>
    -((r - r ^ 2) * cos (κ * r)) / κ + (1 - 2 * r) * sin (κ * r) / κ ^ 2
      + (-2) * cos (κ * r) / κ ^ 3
  have hG : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (r * (1 - r) * sin (κ * r)) r := by
    intro r _
    have hs : HasDerivAt (fun x : ℝ => sin (κ * x)) (cos (κ * r) * κ) r := by
      simpa using ((hasDerivAt_id r).const_mul κ).sin
    have hc : HasDerivAt (fun x : ℝ => cos (κ * x)) (-sin (κ * r) * κ) r := by
      simpa using ((hasDerivAt_id r).const_mul κ).cos
    have hp : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * r) r := by
      exact ((hasDerivAt_id' r).sub (hasDerivAt_pow 2 r)).congr_deriv (by simp)
    have hq : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) r := by
      simpa using ((hasDerivAt_id r).const_mul 2).const_sub 1
    have := ((((hp.mul hc).neg).div_const κ).add ((hq.mul hs).div_const (κ ^ 2))).add
      (hc.const_mul (-2) |>.div_const (κ ^ 3))
    convert this using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun r : ℝ => r * (1 - r) * sin (κ * r)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  simp only [G, cfValue]
  simp
  field_simp
  ring

theorem charFunLimit : CharFunLimit := by
  let F : ℝ → ℝ := fun κ => ∫ r in (0 : ℝ)..1, 12 * r ^ 2 * (1 - r) * sinc (κ * r)
  have hF : Continuous F := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have := continuous_sinc
    fun_prop
  have h0 : F 0 = 1 := by
    simp only [F, zero_mul, sinc_zero, mul_one]
    have := betaMoment 0 (by norm_num)
    simp only [zero_add, Real.rpow_two] at this
    rw [this]; norm_num
  have hev : cfValue =ᶠ[𝓝[≠] (0 : ℝ)] F := by
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hκ' : κ ≠ 0 := hκ
    rw [← charFunRadial κ hκ']
    apply intervalIntegral.integral_congr
    intro r _
    by_cases hr : r = 0
    · simp [hr]
    · simp only [sinc_of_ne_zero (mul_ne_zero hκ' hr)]
  rw [CharFunLimit, tendsto_congr' hev]
  have := hF.tendsto 0
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

abbrev R3 := EuclideanSpace ℝ (Fin 3)

def Φ : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

lemma Φ_mp : MeasurePreserving Φ :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)

lemma Φ_fst (w : R3) : (Φ w).1 = w 0 := rfl
lemma Φ_snd (w : R3) (j : Fin 2) : (Φ w).2 j = w j.succ := rfl

lemma norm_sq_Φ (w : R3) : ‖w‖ ^ 2 = (Φ w).1 ^ 2 + (Φ w).2 0 ^ 2 + (Φ w).2 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Φ_fst, Φ_snd, Fin.succ_zero_eq_one]

lemma disk_volume (a : ℝ) :
    (volume : Measure (Fin 2 → ℝ)).real {y | y 0 ^ 2 + y 1 ^ 2 < a} = π * max a 0 := by
  let T := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hT : MeasurePreserving T := PiLp.volume_preserving_toLp (Fin 2)
  have hset : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < a} = T ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (√a) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
    exact Iff.rfl
  rw [hset, Measure.real, hT.measure_preimage_equiv, EuclideanSpace.volume_ball_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sqrt_nonneg _),
    ENNReal.toReal_ofReal pi_pos.le]
  rcases le_total a 0 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h]
  · rw [Real.sq_sqrt h, max_eq_left h]; ring


lemma ball_indicator_integrable (s : ℝ) (f : R3 → ℝ) (hf : Continuous f) (M : ℝ)
    (hM : ∀ w, |f w| ≤ M) : Integrable ((Metric.ball (0 : R3) s).indicator f) := by
  rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  exact Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by simpa using hM w)

lemma slice (s κ : ℝ) (hs : 0 ≤ s) :
    ∫ w : R3, (Metric.ball (0 : R3) s).indicator (fun w => cos (κ * w 0)) w
      = ∫ x in (-s)..s, π * (s ^ 2 - x ^ 2) * cos (κ * x) := by
  set g : ℝ × (Fin 2 → ℝ) → ℝ := fun p =>
    if p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 < s ^ 2 then cos (κ * p.1) else 0 with hg
  have hgΦ : ∀ w : R3, (Metric.ball (0 : R3) s).indicator (fun w => cos (κ * w 0)) w = g (Φ w) := by
    intro w
    have hiff : ‖w‖ < s ↔ (Φ w).1 ^ 2 + (Φ w).2 0 ^ 2 + (Φ w).2 1 ^ 2 < s ^ 2 := by
      rw [← norm_sq_Φ]; exact (sq_lt_sq₀ (norm_nonneg _) hs).symm
    simp only [hg, Set.indicator, mem_ball_zero_iff]
    exact if_congr hiff rfl rfl
  have hint : Integrable g := by
    have h1 := ball_indicator_integrable s (fun w : R3 => cos (κ * w 0)) (by fun_prop) 1
      (fun w => abs_cos_le_one _)
    have h2 : Integrable (g ∘ Φ) := by
      refine h1.congr (Filter.Eventually.of_forall fun w => ?_)
      exact hgΦ w
    exact (Φ_mp.integrable_comp_emb Φ.measurableEmbedding).mp h2
  have h3 : ∫ w : R3, (Metric.ball (0 : R3) s).indicator (fun w => cos (κ * w 0)) w = ∫ p, g p := by
    simp_rw [hgΦ]
    exact Φ_mp.integral_comp' g
  rw [h3, Measure.volume_eq_prod, integral_prod _ hint]
  have h4 : ∀ x : ℝ, ∫ y : Fin 2 → ℝ, g (x, y)
      = (Ioo (-s) s).indicator (fun x => π * (s ^ 2 - x ^ 2) * cos (κ * x)) x := by
    intro x
    have : (fun y : Fin 2 → ℝ => g (x, y)) =
        {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < s ^ 2 - x ^ 2}.indicator (fun _ => cos (κ * x)) := by
      ext y
      simp only [hg, Set.indicator, mem_ofPred_eq]
      exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
    rw [this, integral_indicator_const _ (by
      have : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < s ^ 2 - x ^ 2} = {y | y 0 ^ 2 + y 1 ^ 2 < s ^ 2 - x ^ 2} := rfl
      exact measurableSet_lt (by fun_prop) measurable_const), disk_volume]
    by_cases hx : x ∈ Ioo (-s) s
    · have : 0 ≤ s ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      simp [Set.indicator, hx, max_eq_left this]
    · have : s ^ 2 - x ^ 2 ≤ 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with h | h <;> nlinarith
      simp [Set.indicator, hx, max_eq_right this]
  simp_rw [h4]
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]



lemma cosInt (s κ : ℝ) (hκ : κ ≠ 0) :
    ∫ x in (-s)..s, π * (s ^ 2 - x ^ 2) * cos (κ * x)
      = π * (4 * (sin (κ * s) - κ * s * cos (κ * s)) / κ ^ 3) := by
  let H : ℝ → ℝ := fun x =>
    π * ((s ^ 2 - x ^ 2) * sin (κ * x) / κ - 2 * x * cos (κ * x) / κ ^ 2
      + 2 * sin (κ * x) / κ ^ 3)
  have hH : ∀ x ∈ uIcc (-s) s, HasDerivAt H (π * (s ^ 2 - x ^ 2) * cos (κ * x)) x := by
    intro x _
    have hs : HasDerivAt (fun x : ℝ => sin (κ * x)) (cos (κ * x) * κ) x := by
      simpa using ((hasDerivAt_id x).const_mul κ).sin
    have hc : HasDerivAt (fun x : ℝ => cos (κ * x)) (-sin (κ * x) * κ) x := by
      simpa using ((hasDerivAt_id x).const_mul κ).cos
    have hp : HasDerivAt (fun x : ℝ => s ^ 2 - x ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (s ^ 2)
    have hq : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have := (((((hp.mul hs).div_const κ).sub ((hq.mul hc).div_const (κ ^ 2))).add
      (hs.const_mul 2 |>.div_const (κ ^ 3))).const_mul π)
    convert this using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => π * (s ^ 2 - x ^ 2) * cos (κ * x)) volume (-s) s := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint]
  simp only [H, mul_neg, sin_neg, cos_neg]
  field_simp
  ring

lemma radialInt (κ : ℝ) (hκ : κ ≠ 0) :
    3 / π * ∫ s in (0 : ℝ)..1, π * (4 * (sin (κ * s) - κ * s * cos (κ * s)) / κ ^ 3)
      = 12 * (2 - 2 * cos κ - κ * sin κ) / κ ^ 4 := by
  let K : ℝ → ℝ := fun s => π * 4 / κ ^ 3 * (-2 * cos (κ * s) / κ - s * sin (κ * s))
  have hK : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt K
      (π * (4 * (sin (κ * s) - κ * s * cos (κ * s)) / κ ^ 3)) s := by
    intro x _
    have hs : HasDerivAt (fun x : ℝ => sin (κ * x)) (cos (κ * x) * κ) x := by
      simpa using ((hasDerivAt_id x).const_mul κ).sin
    have hc : HasDerivAt (fun x : ℝ => cos (κ * x)) (-sin (κ * x) * κ) x := by
      simpa using ((hasDerivAt_id x).const_mul κ).cos
    have := ((((hc.const_mul (-2)).div_const κ).sub ((hasDerivAt_id' x).mul hs)).const_mul
      (π * 4 / κ ^ 3))
    convert this using 1
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun s : ℝ => π * (4 * (sin (κ * s) - κ * s * cos (κ * s)) / κ ^ 3)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hK hint]
  simp only [K]
  have : π ≠ 0 := pi_ne_zero
  simp
  field_simp
  ring



lemma layer (c : R3 → ℝ) (hc : Continuous c) (hb : ∀ w, |c w| ≤ 1) :
    ∫ w in Metric.ball (0 : R3) 1, ballDensity w * c w
      = 3 / π * ∫ s in Ioc (0 : ℝ) 1, ∫ w : R3, (Metric.ball (0 : R3) s).indicator c w := by
  have hpt : ∀ w ∈ Metric.ball (0 : R3) 1, ballDensity w * c w
      = 3 / π * ∫ s in Ioc (0 : ℝ) 1, (Metric.ball (0 : R3) s).indicator c w := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have e1 : ∀ s : ℝ, (Metric.ball (0 : R3) s).indicator c w
        = (Ioi ‖w‖).indicator (fun _ => c w) s := by
      intro s; simp [Set.indicator]
    simp_rw [e1]
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_eq_right.mpr (norm_nonneg w),
      setIntegral_const, Real.volume_real_Ioc_of_le hw.le, smul_eq_mul]
    simp only [ballDensity]
    ring
  rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt, integral_const_mul]
  congr 1
  have hmeas : Measurable (fun p : R3 × ℝ => (Metric.ball (0 : R3) p.2).indicator c p.1) := by
    have : (fun p : R3 × ℝ => (Metric.ball (0 : R3) p.2).indicator c p.1)
        = fun p => if ‖p.1‖ < p.2 then c p.1 else 0 := by
      ext p; simp [Set.indicator]
    rw [this]
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : R3) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hI : Integrable (Function.uncurry fun (w : R3) (s : ℝ) => (Metric.ball (0 : R3) s).indicator c w)
      ((volume.restrict (Metric.ball (0 : R3) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound (C := 1) hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, Set.indicator]
    split_ifs
    · simpa using hb _
    · simp
  rw [integral_integral_swap hI]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw =>
    Set.indicator_of_notMem (fun h => hw (Metric.ball_subset_ball hs.2 h)) _)

lemma sin_vanish (k : R3) :
    ∫ w in Metric.ball (0 : R3) 1, ballDensity w * sin ⟪k, w⟫ = 0 := by
  set f : R3 → ℝ := (Metric.ball (0 : R3) 1).indicator (fun w => ballDensity w * sin ⟪k, w⟫) with hf
  have h1 : ∫ w, f w = ∫ w in Metric.ball (0 : R3) 1, ballDensity w * sin ⟪k, w⟫ :=
    integral_indicator Metric.isOpen_ball.measurableSet
  have h2 : ∀ w, f (-w) = - f w := by
    intro w
    by_cases hw : ‖w‖ < 1
    · simp [hf, hw, ballDensity, inner_neg_right, Real.sin_neg]
    · simp [hf, hw]
  have h3 : ∫ w, f (-w) = ∫ w, f w := integral_neg_eq_self f volume
  simp_rw [h2] at h3
  rw [integral_neg] at h3
  linarith

lemma axisCos (κ : ℝ) (hκ : κ ≠ 0) :
    ∫ w in Metric.ball (0 : R3) 1, ballDensity w * cos (κ * w 0) = cfValue κ := by
  rw [layer (fun w => cos (κ * w 0)) (by fun_prop) (fun w => abs_cos_le_one _)]
  have : ∫ s in Ioc (0 : ℝ) 1, ∫ w : R3, (Metric.ball (0 : R3) s).indicator (fun w => cos (κ * w 0)) w
      = ∫ s in Ioc (0 : ℝ) 1, π * (4 * (sin (κ * s) - κ * s * cos (κ * s)) / κ ^ 3) := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    simp only
    rw [slice s κ hs.1.le, cosInt s κ hκ]
  rw [this, ← intervalIntegral.integral_of_le zero_le_one, radialInt κ hκ]
  rfl

lemma rotate (k : R3) :
    ∫ w in Metric.ball (0 : R3) 1, ballDensity w * cos ⟪k, w⟫
      = ∫ w in Metric.ball (0 : R3) 1, ballDensity w * cos (‖k‖ * w 0) := by
  let e : R3 := EuclideanSpace.single 0 ‖k‖
  have he : ‖k‖ = ‖e‖ := by simp [e]
  let R : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (k - e))ᗮ
  have hRk : R k = e := Submodule.reflection_sub he
  have key : ∀ w, ⟪k, w⟫ = ‖k‖ * (R w) 0 := by
    intro w
    rw [← LinearIsometryEquiv.inner_map_map R k w, hRk]
    simp [e, EuclideanSpace.inner_single_left]
  have hpre : R ⁻¹' Metric.ball (0 : R3) 1 = Metric.ball (0 : R3) 1 := by
    ext w; simp
  have := (R.measurePreserving).setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
    (fun y : R3 => ballDensity y * cos (‖k‖ * y 0)) (Metric.ball (0 : R3) 1)
  rw [hpre] at this
  rw [← this]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun w _ => ?_)
  simp only [ballDensity, LinearIsometryEquiv.norm_map, key]

lemma intOnBall (g : R3 → ℝ) (hg : Continuous g) : IntegrableOn g (Metric.ball (0 : R3) 1) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall

theorem charFun3D : CharFun3D := by
  intro k hk
  have hκ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hcos : ∫ w in Metric.ball (0 : R3) 1, ballDensity w * cos ⟪k, w⟫ = cfValue ‖k‖ := by
    rw [rotate, axisCos _ hκ]
  have hsin := sin_vanish k
  have hi1 : IntegrableOn (fun w : R3 => ballDensity w * cos ⟪k, w⟫) (Metric.ball (0 : R3) 1) :=
    intOnBall _ (by unfold ballDensity; fun_prop)
  have hi2 : IntegrableOn (fun w : R3 => ballDensity w * sin ⟪k, w⟫) (Metric.ball (0 : R3) 1) :=
    intOnBall _ (by unfold ballDensity; fun_prop)
  have hpt : ∀ w : R3, (ballDensity w : ℂ) * Complex.exp (Complex.I * (⟪k, w⟫ : ℂ))
      = ((ballDensity w * cos ⟪k, w⟫ : ℝ) : ℂ) + Complex.I * ((ballDensity w * sin ⟪k, w⟫ : ℝ) : ℂ) := by
    intro w
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [hpt]
  have hi1' : Integrable (fun w : R3 => ((ballDensity w * cos ⟪k, w⟫ : ℝ) : ℂ))
      (volume.restrict (Metric.ball (0 : R3) 1)) := hi1.ofReal
  have hi2' : Integrable (fun w : R3 => Complex.I * ((ballDensity w * sin ⟪k, w⟫ : ℝ) : ℂ))
      (volume.restrict (Metric.ball (0 : R3) 1)) := hi2.ofReal.const_mul Complex.I
  rw [integral_add hi1' hi2', integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, hcos, hsin]
  simp

end NewEigenvalues
