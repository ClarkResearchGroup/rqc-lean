import RqcLean.Haar.Poincare.Path

/-!
# Integration by parts on the unitary group

* `hasDerivAt_linear`: a real-linear map of a differentiable curve of matrices.
* `hasDerivAt_conj_path`: the curve `θ ↦ e^(-iθK) M e^(iθK)` has derivative `i (M K - K M)` at `θ = 0`.
* **`integral_deriv_path_eq_zero`**: if `F'(g)` is the derivative of `θ ↦ F(g e^(iθK))` at `θ = 0`, for a fixed
  Hermitian matrix `K` and every `g`, then `∫ F' = 0` for the Haar measure.

The last statement follows by integrating the derivative over `θ` in `[0, 1]`: the total change `F(g e^(iK)) - F(g)` has
mean zero, and by invariance of the Haar measure the mean of the derivative does not depend on `θ`.
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc.Poincare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the path through `g` is `g` times the path through `1` -/
theorem pathUG_eq_mul (g : UGι ι) {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (θ : ℝ) :
    pathUG g hK θ = g * pathUG 1 hK θ :=
  Subtype.ext (by simp [coe_pathUG, pathU])

/-- **Integration by parts on the unitary group.** The mean of the derivative of a function in a fixed direction is
zero. -/
theorem integral_deriv_path_eq_zero {K : Matrix ι ι ℂ} (hK : K.IsHermitian) {F F' : UGι ι → ℂ} (hF : Continuous F)
    (hF' : Continuous F') (hd : ∀ g, HasDerivAt (fun θ : ℝ => F (pathUG g hK θ)) (F' g) 0) :
    ∫ g, F' g ∂haarι ι = 0 := by
  have hadd : ∀ (g : UGι ι) (s t : ℝ), pathUG (pathUG g hK s) hK t = pathUG g hK (s + t) := fun g s t =>
    Subtype.ext (pathU_add _ _ _ _)
  have hderiv : ∀ (g : UGι ι) (θ : ℝ), HasDerivAt (fun t : ℝ => F (pathUG g hK t)) (F' (pathUG g hK θ)) θ := by
    intro g θ
    have h := hd (pathUG g hK θ)
    simp only [hadd] at h
    rw [← sub_self θ] at h
    have h1 := h.comp_sub_const θ θ
    simpa only [add_sub_cancel] using h1
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 1) with hμ
  have hc : Continuous fun p : UGι ι × ℝ => F' (pathUG p.1 hK p.2) :=
    hF'.comp ((continuous_pathUG hK).comp (continuous_snd.prodMk continuous_fst))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF'.continuousOn
  have hint : Integrable (fun p : UGι ι × ℝ => F' (pathUG p.1 hK p.2)) ((haarι ι).prod μ) :=
    Integrable.of_bound hc.aestronglyMeasurable M (Filter.Eventually.of_forall fun p => hM _ (Set.mem_univ _))
  have h0 : ∀ g : UGι ι, pathUG g hK 0 = g := fun g => Subtype.ext (pathU_zero _ _)
  have hftc : ∀ g, ∫ θ, F' (pathUG g hK θ) ∂μ = F (pathUG g hK 1) - F g := by
    intro g
    have hg : Continuous fun θ => F' (pathUG g hK θ) := hc.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv g θ) (hg.intervalIntegrable 0 1)
    rwa [intervalIntegral.integral_of_le zero_le_one, h0] at h
  have hinv : ∀ (G : UGι ι → ℂ) (θ : ℝ), ∫ g, G (pathUG g hK θ) ∂haarι ι = ∫ g, G g ∂haarι ι := by
    intro G θ
    have h : ∀ g : UGι ι, G (pathUG g hK θ) = G (g * pathUG 1 hK θ) := fun g => congrArg G (pathUG_eq_mul g hK θ)
    simp only [h]
    exact integral_mul_right_eq_self G _
  have hF1 : Continuous fun g => F (pathUG g hK 1) :=
    hF.comp ((continuous_pathUG hK).comp (continuous_const.prodMk continuous_id))
  have h1 : ∫ g, ∫ θ, F' (pathUG g hK θ) ∂μ ∂haarι ι = 0 := by
    simp only [hftc]
    rw [integral_sub (integrable_of_continuous _ hF1) (integrable_of_continuous _ hF), hinv F 1, sub_self]
  rw [integral_integral_swap hint] at h1
  simpa only [hinv F', integral_const, hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le zero_le_one,
    sub_zero, one_smul] using h1

section Curves

open scoped Matrix.Norms.Operator

omit [DecidableEq ι] in
/-- a real-linear map of a differentiable curve of matrices -/
theorem hasDerivAt_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Matrix ι ι ℂ →ₗ[ℝ] E)
    {X : ℝ → Matrix ι ι ℂ} {X' : Matrix ι ι ℂ} {θ : ℝ} (h : HasDerivAt X X' θ) :
    HasDerivAt (fun t => L (X t)) (L X') θ :=
  (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt θ h

/-- the derivative of `θ ↦ e^(-iθK) M e^(iθK)` at `θ = 0` is `i (M K - K M)` -/
theorem hasDerivAt_conj_path {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (M : Matrix ι ι ℂ) :
    HasDerivAt (fun θ : ℝ => (pathU 1 K θ)ᴴ * M * pathU 1 K θ) (Complex.I • (M * K - K * M)) 0 := by
  have h1 := hasDerivAt_pathU 1 K 0
  have h2 : HasDerivAt (fun t : ℝ => pathU 1 K (-t)) ((-1 : ℝ) • (pathU 1 K (-0) * (Complex.I • K))) 0 :=
    (hasDerivAt_pathU 1 K (-0)).scomp 0 (hasDerivAt_neg 0)
  have e : (fun θ : ℝ => (pathU 1 K θ)ᴴ * M * pathU 1 K θ) = fun θ : ℝ => pathU 1 K (-θ) * M * pathU 1 K θ := by
    funext θ
    have h3 : (pathU 1 K θ)ᴴ = pathU 1 K (-θ) := by
      rw [pathU, pathU, Matrix.one_mul, Matrix.one_mul, conjTranspose_exp_path hK]
    rw [h3]
  rw [e]
  refine ((h2.mul_const M).mul h1).congr_deriv ?_
  simp only [neg_zero, pathU_zero, Matrix.one_mul, Matrix.mul_one, neg_smul, one_smul, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub]
  abel

end Curves

end Rqc.Poincare

end
