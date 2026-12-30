import RqcLean.Matrix.Projections.ShiftedPower
import RqcLean.Probability.Integrable

/-!
# Low parts of two operators, compared by random unitaries

Let `A, B ≥ 0` be commuting operators on a finite-dimensional Hilbert space, and `U g` a random operator that commutes
with `B`. Suppose that for eigenvectors of `B` with a large eigenvalue, `A` is large after `U g`, in the mean. A vector
that is almost fixed by all `U g` then has almost no part with small `A` and large `B`.

## Main result

* **`norm_specLow_mul_one_sub_specLow_le`**: `‖1(A ≤ τ) 1(B > w) x‖ ≤ (δ + ((1 + τ)^r β)^(1/2)) ‖x‖`, if
  `‖U g x - x‖ ≤ δ ‖x‖` and the mean of `(1 + A)^(-r)` after `U g` is at most `β` on eigenvectors with `B > w`.

**Proof idea.** `1(A ≤ τ) ≤ (1 + τ)^r (1 + A)^(-r)`. The mean `M` of `(U g)* (1 + A)^(-r) U g` commutes with `B`, so the
bound for eigenvectors holds for all vectors with `B > w`. Replacing `x` by `U g x` costs `δ`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Rqc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A B : H →L[ℂ] H}

/-- A negative power of `1 + A` is at most one. -/
theorem re_inner_shiftRpow_neg_le (hA : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r) (y : H) :
    (⟪y, shiftRpow 1 A (-r) y⟫_ℂ).re ≤ ‖y‖ ^ 2 := by
  have h1 := re_inner_le_of_eigenvectors (S := shiftRpow 1 A (-r)) (T := (1 : H →L[ℂ] H)) (IsSelfAdjoint.of_nonneg hA)
    (isSelfAdjoint_shiftRpow A (-r)) (IsSelfAdjoint.one _) (commute_shiftRpow (Commute.refl A) _).symm
    (Commute.one_left A) (fun v z hz0 hz => by
      have hv := eigenvalue_nonneg_of_nonneg hA hz0 hz
      have h2 : (1 + v) ^ (-r) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hv]) (neg_nonpos.2 hr)
      rw [re_inner_of_eigenvector (shiftRpow_apply_of_eigenvector one_pos hA hz _)]
      refine (mul_le_of_le_one_left (sq_nonneg _) h2).trans_eq ?_
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm) y
  exact h1.trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) y)

/-- The spectral projection to `A ≤ τ` is at most `(1 + τ)^r (1 + A)^(-r)`. -/
theorem norm_sq_specLow_apply_le (hA : 0 ≤ A) {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (y : H) :
    ‖specLow A τ y‖ ^ 2 ≤ (1 + τ) ^ r * (⟪y, shiftRpow 1 A (-r) y⟫_ℂ).re := by
  have hAs := IsSelfAdjoint.of_nonneg hA
  have hQ := isStarProjection_specLow hAs τ
  have h1τ : 0 < 1 + τ := by linarith only [hτ]
  have h1 := re_inner_le_of_eigenvectors (S := specLow A τ) (T := (1 + τ) ^ r • shiftRpow 1 A (-r)) hAs
    hQ.isSelfAdjoint ((IsSelfAdjoint.all _).smul (isSelfAdjoint_shiftRpow A (-r)))
    (commute_specLow (Commute.refl A) τ).symm ((commute_shiftRpow (Commute.refl A) _).symm.smul_left _)
    (fun v z hz0 hz => by
      have hv := eigenvalue_nonneg_of_nonneg hA hz0 hz
      have h1v : 0 < 1 + v := by linarith only [hv]
      have h3 : ((1 + τ) ^ r • shiftRpow 1 A (-r)) z = (((1 + τ) ^ r * (1 + v) ^ (-r) : ℝ) : ℂ) • z := by
        change (((1 + τ) ^ r : ℝ) : ℂ) • shiftRpow 1 A (-r) z = _
        rw [shiftRpow_apply_of_eigenvector one_pos hA hz, smul_smul, Complex.ofReal_mul]
      rw [re_inner_of_eigenvector h3]
      by_cases hvτ : v ≤ τ
      · rw [specLow_apply_of_le hAs hz hvτ, show (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
        refine le_mul_of_one_le_left (sq_nonneg _) ?_
        rw [Real.rpow_neg h1v.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h1v r)]
        exact Real.rpow_le_rpow h1v.le (by linarith only [hvτ]) hr
      · rw [specLow_apply_of_lt hAs hz (not_le.1 hvτ), inner_zero_right, Complex.zero_re]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h1τ.le _) (Real.rpow_nonneg h1v.le _)) (sq_nonneg _)) y
  have h2 : ‖specLow A τ y‖ ^ 2 = (⟪y, specLow A τ y⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner_of_isStarProjection hQ y]
    exact congrArg Complex.re (hQ.isSelfAdjoint.isSymmetric y y)
  rw [h2]
  refine h1.trans_eq ?_
  change (⟪y, (((1 + τ) ^ r : ℝ) : ℂ) • shiftRpow 1 A (-r) y⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]

/-- **Low parts and random unitaries.** See the header of the file. -/
theorem norm_specLow_mul_one_sub_specLow_le {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {ν : Measure G} [IsProbabilityMeasure ν] {U : G → H →L[ℂ] H} (hU : Continuous U)
    (hU1 : ∀ g, star (U g) * U g = 1) (hUB : ∀ g, Commute (U g) B) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : Commute A B)
    {r β τ w δ : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (h : ∀ (c : ℝ) (y : H), B y = (c : ℂ) • y → w < c →
      ∫ g, (⟪U g y, shiftRpow 1 A (-r) (U g y)⟫_ℂ).re ∂ν ≤ β * ‖y‖ ^ 2)
    {x : H} (hx : ∀ᵐ g ∂ν, ‖U g x - x‖ ≤ δ * ‖x‖) :
    ‖specLow A τ ((1 - specLow B w) x)‖ ≤ (δ + √((1 + τ) ^ r * β)) * ‖x‖ := by
  have hBs := IsSelfAdjoint.of_nonneg hB
  have hQA := isStarProjection_specLow (IsSelfAdjoint.of_nonneg hA) τ
  have hQB := isStarProjection_specLow hBs w
  have hτ0 : 0 ≤ (1 + τ) ^ r := Real.rpow_nonneg (by linarith only [hτ]) _
  have hUn : ∀ g y, ‖U g y‖ ≤ ‖y‖ := fun g y => by
    have h1 : ⟪y, (star (U g) * U g) y⟫_ℂ = ⟪U g y, U g y⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hU1] at h1
    have h2 : ‖y‖ ^ 2 = ‖U g y‖ ^ 2 := by
      rw [← show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y,
        ← show (⟪U g y, U g y⟫_ℂ).re = ‖U g y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (U g y)]
      exact congrArg Complex.re h1
    exact le_of_sq_le_sq h2.ge (norm_nonneg y)
  -- the mean of the powers after `U g`
  obtain ⟨F, hF⟩ : ∃ F : G → H →L[ℂ] H, F = fun g => star (U g) * shiftRpow 1 A (-r) * U g := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact (hU.star.mul continuous_const).mul hU
  have hFi : Integrable F ν := integrable_of_continuous ν hFc
  have hFs : ∀ g, IsSelfAdjoint (F g) := fun g => by
    rw [IsSelfAdjoint, hF]
    change star (star (U g) * shiftRpow 1 A (-r) * U g) = _
    rw [star_mul, star_mul, star_star, (isSelfAdjoint_shiftRpow A (-r)).star_eq, ← mul_assoc]
  have hFf : ∀ g y, (⟪y, F g y⟫_ℂ).re = (⟪U g y, shiftRpow 1 A (-r) (U g y)⟫_ℂ).re := fun g y => by
    rw [hF]
    change (⟪y, star (U g) (shiftRpow 1 A (-r) (U g y))⟫_ℂ).re = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hFq : ∀ y, Integrable (fun g => (⟪y, F g y⟫_ℂ).re) ν := fun y => by
    let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
      Complex.reCLM ∘L (((innerSL ℂ y) ∘L (ContinuousLinearMap.apply ℂ H y)).restrictScalars ℝ)
    exact L.integrable_comp hFi
  have hFq' : ∀ y, Integrable (fun g => (⟪U g y, shiftRpow 1 A (-r) (U g y)⟫_ℂ).re) ν := fun y => by
    have h1 := hFq y
    simp only [hFf] at h1
    exact h1
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ g, F g ∂ν := ⟨_, rfl⟩
  have hMs : IsSelfAdjoint M := by
    rw [hM]
    exact isSelfAdjoint_integral hFs
  have hMf : ∀ y, (⟪y, M y⟫_ℂ).re = ∫ g, (⟪U g y, shiftRpow 1 A (-r) (U g y)⟫_ℂ).re ∂ν := fun y => by
    rw [hM, re_inner_integral_apply hFi]
    simp only [hFf]
  have hMB : Commute M B := by
    have h1 : ∀ g, ‖B * F g - F g * B‖ ≤ 0 := fun g => by
      have h2 : Commute (star (U g)) B := by
        have h3 := congrArg star (hUB g).eq
        rw [star_mul, star_mul, hBs.star_eq] at h3
        exact h3.symm
      have h4 : Commute (F g) B := by
        rw [hF]
        exact (h2.mul_left (commute_shiftRpow hAB.symm _).symm).mul_left (hUB g)
      rw [h4.eq, sub_self, norm_zero]
    rw [hM]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (norm_commutator_integral_le hFi B h1))).symm
  -- the bound for all vectors with `B > w`
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - specLow B w) x := ⟨_, rfl⟩
  have hz0 : specLow B w z = 0 := by
    have h1 : specLow B w * (1 - specLow B w) = 0 := by
      rw [mul_sub, mul_one, hQB.isIdempotentElem.eq, sub_self]
    rw [hz]
    exact DFunLike.congr_fun h1 x
  have hz1 : ‖z‖ ≤ ‖x‖ := by
    rw [hz]
    exact norm_apply_le_of_isStarProjection hQB.one_sub x
  have hMz : (⟪z, M z⟫_ℂ).re ≤ β * ‖z‖ ^ 2 := by
    have h1 := re_inner_le_of_eigenvectors (S := M) (T := β • (1 : H →L[ℂ] H) + specLow B w) hBs hMs
      (((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one (H →L[ℂ] H))).add hQB.isSelfAdjoint) hMB
      (((Commute.one_left B).smul_left _).add_left (commute_specLow (Commute.refl B) w).symm)
      (fun c y _ hy => by
        by_cases hc : c ≤ w
        · have h5 : (β • (1 : H →L[ℂ] H) + specLow B w) y = ((β + 1 : ℝ) : ℂ) • y := by
            change ((β : ℝ) : ℂ) • y + specLow B w y = _
            rw [specLow_apply_of_le hBs hy hc, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
          rw [re_inner_of_eigenvector h5, hMf]
          have h6 : ∫ g, (⟪U g y, shiftRpow 1 A (-r) (U g y)⟫_ℂ).re ∂ν ≤ ∫ _g, ‖y‖ ^ 2 ∂ν :=
            integral_mono_ae (hFq' y) (integrable_const _)
              (.of_forall fun g => (re_inner_shiftRpow_neg_le hA hr _).trans
                (pow_le_pow_left₀ (norm_nonneg _) (hUn g y) 2))
          rw [integral_const, probReal_univ, one_smul] at h6
          have h7 := mul_nonneg hβ (sq_nonneg ‖y‖)
          linarith only [h6, h7]
        · have h5 : (β • (1 : H →L[ℂ] H) + specLow B w) y = ((β : ℝ) : ℂ) • y := by
            change ((β : ℝ) : ℂ) • y + specLow B w y = _
            rw [specLow_apply_of_lt hBs hy (not_le.1 hc), add_zero]
          rw [re_inner_of_eigenvector h5, hMf]
          exact h c y hy (not_le.1 hc)) z
    refine h1.trans_eq (re_inner_of_eigenvector ?_)
    change ((β : ℝ) : ℂ) • z + specLow B w z = _
    rw [hz0, add_zero]
  -- the replacement of `x` by `U g x`
  rw [← hz]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖specLow A τ z‖ - δ * ‖x‖ := ⟨_, rfl⟩
  have hρ1 : ρ ≤ √((1 + τ) ^ r * β) * ‖x‖ := by
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · exact hρ0.trans (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have h1 : ∀ᵐ g ∂ν, ρ ^ 2 ≤ (1 + τ) ^ r * (⟪z, F g z⟫_ℂ).re := by
      filter_upwards [hx] with g hg
      have h2 : specLow A τ z = specLow A τ (U g z) - specLow A τ ((1 - specLow B w) (U g x - x)) := by
        have h3 : (1 - specLow B w) (U g x) = U g z := by
          have h4 : Commute (U g) (1 - specLow B w) := (Commute.one_right _).sub_right (commute_specLow (hUB g) w)
          rw [hz]
          exact (DFunLike.congr_fun h4.eq x).symm
        rw [map_sub (1 - specLow B w), h3, ← hz, map_sub, sub_sub_cancel]
      have h3 : ‖specLow A τ ((1 - specLow B w) (U g x - x))‖ ≤ δ * ‖x‖ :=
        (norm_apply_le_of_isStarProjection hQA _).trans
          ((norm_apply_le_of_isStarProjection hQB.one_sub _).trans hg)
      have h4 : ρ ≤ ‖specLow A τ (U g z)‖ := by
        have h5 := norm_sub_le (specLow A τ (U g z)) (specLow A τ ((1 - specLow B w) (U g x - x)))
        rw [← h2] at h5
        rw [hρ]
        linarith only [h5, h3]
      rw [hFf]
      exact (pow_le_pow_left₀ hρ0.le h4 2).trans (norm_sq_specLow_apply_le hA hr hτ _)
    have h2 : ρ ^ 2 ≤ (1 + τ) ^ r * (⟪z, M z⟫_ℂ).re := by
      have h3 := integral_mono_ae (integrable_const (ρ ^ 2)) ((hFq z).const_mul ((1 + τ) ^ r)) h1
      rw [integral_const, probReal_univ, one_smul, integral_const_mul] at h3
      rw [hM, re_inner_integral_apply hFi]
      exact h3
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hτ0 hβ), mul_assoc]
    refine h2.trans (mul_le_mul_of_nonneg_left (hMz.trans ?_) hτ0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz1 2) hβ
  rw [add_mul]
  linarith only [hρ, hρ1]

end Rqc

end
