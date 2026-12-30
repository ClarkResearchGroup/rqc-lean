import RqcLean.Matrix.Projections.ShiftedPower

/-!
# Small parts of two almost commuting operators

Let `A ≥ 0`, `B` and `W` be self-adjoint operators on a finite-dimensional Hilbert space. Suppose that `W` commutes
with `A`, that `W ≤ A + B` up to a small error, and that `A` and `B` almost commute, both on an eigenspace of `W`. If
`x` is in this eigenspace, `B x` is small and the eigenvalue `lam` of `W` is large, then the part of `x` with small `A`
is small.

## Main result

* **`norm_sq_specLow_apply_le_of_almost_commute`**: `lam ‖1(A ≤ T) x‖² ≤ 4 (T / 4 + v + ε + ε') ‖x‖²` if `T ≥ 1` and
  `‖B x‖ ≤ v ‖x‖`.

**Proof idea.** Let `z` be the solution of `(T + A) z = T x`. This is a smooth cut-off: `⟨z, A z⟩ ≤ T ‖x‖² / 4`, and `z`
has the norm of `x` up to a factor `2` on the part with `A ≤ T`. As `[A, B] z` is small, `B z` is almost as small as
`B x`. So `lam ‖z‖² = ⟨z, W z⟩` is small. No functional calculus for `B` and no smooth functions are needed.
-/

open scoped InnerProductSpace

noncomputable section

namespace Rqc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T + A` increases the norm at least by the factor `T`, if `A ≥ 0`. -/
theorem mul_norm_le_norm_smul_add {A : H →L[ℂ] H} (hA : ∀ y, 0 ≤ (⟪y, A y⟫_ℂ).re) (T : ℝ) (y : H) :
    T * ‖y‖ ≤ ‖(T : ℂ) • y + A y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero, mul_zero]
    exact norm_nonneg _
  have h1 : (⟪y, (T : ℂ) • y + A y⟫_ℂ).re = T * ‖y‖ ^ 2 + (⟪y, A y⟫_ℂ).re := by
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]
  have h2 : (⟪y, (T : ℂ) • y + A y⟫_ℂ).re ≤ ‖y‖ * ‖(T : ℂ) • y + A y‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  have h3 : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine le_of_mul_le_mul_left ?_ h3
  have h4 := hA y
  rw [h1] at h2
  linarith only [h2, h4]

variable [CompleteSpace H] [FiniteDimensional ℂ H]

/-- The equation `(T + A) z = T x` has a solution, given by an operator that commutes with everything that commutes
with `A`. -/
theorem exists_resolvent {A : H →L[ℂ] H} (hA : 0 ≤ A) {T : ℝ} (hT : 0 < T) : ∃ F : H →L[ℂ] H,
    (∀ x, (T : ℂ) • F x + A (F x) = (T : ℂ) • x) ∧ ∀ K : H →L[ℂ] H, Commute K A → Commute K F := by
  refine ⟨(T : ℂ) • shiftRpow T A (-1), fun x => ?_, fun K hK => (commute_shiftRpow hK _).smul_right _⟩
  have h1 : ((T : ℂ) • (1 : H →L[ℂ] H) + A) * ((T : ℂ) • shiftRpow T A (-1)) = (T : ℂ) • (1 : H →L[ℂ] H) :=
    clm_ext_of_eigenvectors (IsSelfAdjoint.of_nonneg hA) fun c v hv => by
      rcases eq_or_ne v 0 with rfl | hv0
      · rw [map_zero, map_zero]
      have hc := eigenvalue_nonneg_of_nonneg hA hv0 hv
      have hTc : T + c ≠ 0 := (add_pos_of_pos_of_nonneg hT hc).ne'
      have h2 : ((T : ℂ) • shiftRpow T A (-1)) v = ((T * (T + c)⁻¹ : ℝ) : ℂ) • v := by
        change (T : ℂ) • shiftRpow T A (-1) v = _
        rw [shiftRpow_apply_of_eigenvector hT hA hv, Real.rpow_neg_one, smul_smul, Complex.ofReal_mul]
      rw [mul_apply_eq_comp, h2, map_smul]
      change ((T * (T + c)⁻¹ : ℝ) : ℂ) • ((T : ℂ) • v + A v) = (T : ℂ) • v
      rw [hv, ← add_smul, smul_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul, mul_assoc, inv_mul_cancel₀ hTc,
        mul_one]
  have h2 := DFunLike.congr_fun h1 x
  exact h2

/-- On the range of the spectral projection to `A ≤ T`, the norm of `A` is at most `T`. -/
theorem norm_apply_le_of_specLow_eq {A : H →L[ℂ] H} (hA : 0 ≤ A) {T : ℝ} (hT : 0 ≤ T) {y : H}
    (hy : specLow A T y = y) : ‖A y‖ ≤ T * ‖y‖ := by
  have hAs := IsSelfAdjoint.of_nonneg hA
  have hP := isStarProjection_specLow hAs T
  have hPA := (commute_specLow (Commute.refl A) T).symm
  have hT2 : ∀ u : H, ((T ^ 2 : ℝ) • (1 : H →L[ℂ] H)) u = ((T ^ 2 : ℝ) : ℂ) • u := fun _ => rfl
  -- compare `A²` with `T²` on the eigenvectors of `A`
  have h1 := re_inner_le_of_eigenvectors (S := specLow A T * (A * A) * specLow A T)
    (T := (T ^ 2 : ℝ) • (1 : H →L[ℂ] H)) hAs
    (by rw [IsSelfAdjoint, star_mul, star_mul, star_mul, hP.isSelfAdjoint.star_eq, hAs.star_eq, ← mul_assoc, ← mul_assoc,
      mul_assoc _ A A])
    ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
    ((hPA.mul_left ((Commute.refl A).mul_left (Commute.refl A))).mul_left hPA) ((Commute.one_left A).smul_left _)
    (fun c u hu0 hu => by
      have hc := eigenvalue_nonneg_of_nonneg hA hu0 hu
      rw [re_inner_of_eigenvector (hT2 u)]
      by_cases hcT : c ≤ T
      · have h2 : (specLow A T * (A * A) * specLow A T) u = ((c * c : ℝ) : ℂ) • u := by
          change specLow A T (A (A (specLow A T u))) = _
          rw [specLow_apply_of_le hAs hu hcT, hu, map_smul, hu, map_smul, map_smul, specLow_apply_of_le hAs hu hcT,
            smul_smul, Complex.ofReal_mul]
        rw [re_inner_of_eigenvector h2]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq]
        exact pow_le_pow_left₀ hc hcT 2
      · have h2 : (specLow A T * (A * A) * specLow A T) u = 0 := by
          change specLow A T (A (A (specLow A T u))) = _
          rw [specLow_apply_of_lt hAs hu (not_le.1 hcT), map_zero, map_zero, map_zero]
        rw [h2, inner_zero_right, Complex.zero_re]
        positivity) y
  have h2 : (⟪y, (specLow A T * (A * A) * specLow A T) y⟫_ℂ).re = ‖A y‖ ^ 2 := by
    change (⟪y, specLow A T (A (A (specLow A T y)))⟫_ℂ).re = _
    rw [hy]
    have h3 : ⟪specLow A T y, A (A y)⟫_ℂ = ⟪y, specLow A T (A (A y))⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
    have h4 : ⟪A y, A y⟫_ℂ = ⟪y, A (A y)⟫_ℂ := hAs.isSymmetric _ _
    rw [← h3, hy, ← h4]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h2, re_inner_of_eigenvector (hT2 y), ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg hT (norm_nonneg _))

/-- **Small parts of two almost commuting operators.** See the header of the file. -/
theorem norm_sq_specLow_apply_le_of_almost_commute {A B W : H →L[ℂ] H} (hA : 0 ≤ A) (hWA : Commute W A)
    {T v ε ε' lam : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (h1 : ∀ z, W z = (lam : ℂ) • z → (⟪z, W z⟫_ℂ).re ≤ (⟪z, A z⟫_ℂ).re + (⟪z, B z⟫_ℂ).re + ε * ‖z‖ ^ 2)
    (h2 : ∀ z, W z = (lam : ℂ) • z → ‖(A * B - B * A) z‖ ≤ ε' * ‖z‖)
    {x : H} (hx : W x = (lam : ℂ) • x) (hBx : ‖B x‖ ≤ v * ‖x‖) (hlam : 0 ≤ lam) :
    lam * ‖specLow A T x‖ ^ 2 ≤ 4 * (T / 4 + v + ε + ε') * ‖x‖ ^ 2 := by
  have hT0 : 0 < T := one_pos.trans_le hT
  have hAs := IsSelfAdjoint.of_nonneg hA
  have hA0 : ∀ y, 0 ≤ (⟪y, A y⟫_ℂ).re := fun y =>
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_right y
  have hP := isStarProjection_specLow hAs T
  obtain ⟨F, hF, hFc⟩ := exists_resolvent hA hT0
  obtain ⟨z, hz⟩ : ∃ z, z = F x := ⟨_, rfl⟩
  have hFx : (T : ℂ) • z + A z = (T : ℂ) • x := by
    rw [hz]
    exact hF x
  have hnT : ∀ y : H, ‖(T : ℂ) • y‖ = T * ‖y‖ := fun y => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  -- `z` is in the same eigenspace of `W` and not longer than `x`
  have hWz : W z = (lam : ℂ) • z := by
    rw [hz, ← mul_apply_eq_comp, (hFc W hWA).eq, mul_apply_eq_comp, hx, map_smul]
  have hzx : ‖z‖ ≤ ‖x‖ := by
    have h3 := mul_norm_le_norm_smul_add hA0 T z
    rw [hFx, hnT] at h3
    exact le_of_mul_le_mul_left h3 hT0
  -- the quadratic form of `A` at `z`
  have hAz : (⟪z, A z⟫_ℂ).re ≤ T / 4 * ‖x‖ ^ 2 := by
    have h3 : A z = (T : ℂ) • x - (T : ℂ) • z := by
      rw [← hFx, add_sub_cancel_left]
    have h4 : (⟪z, x⟫_ℂ).re ≤ ‖z‖ * ‖x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    rw [h3, inner_sub_right, inner_smul_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, show (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
    have h5 := mul_le_mul_of_nonneg_left h4 hT0.le
    have h6 := mul_nonneg hT0.le (sq_nonneg (‖z‖ - ‖x‖ / 2))
    linarith only [h5, h6]
  -- `B z` is almost as small as `B x`
  have hBz : ‖B z‖ ≤ (v + ε') * ‖x‖ := by
    have h3 : (T : ℂ) • B z + A (B z) = (T : ℂ) • B x + (A * B - B * A) z := by
      have h4 : (A * B - B * A) z = A (B z) - B (A z) := rfl
      have h5 := congrArg B hFx
      rw [map_add, map_smul, map_smul] at h5
      rw [h4, ← h5]
      abel
    have h4 := mul_norm_le_norm_smul_add hA0 T (B z)
    rw [h3] at h4
    have h5 := norm_add_le ((T : ℂ) • B x) ((A * B - B * A) z)
    rw [hnT] at h5
    have h6 := h2 z hWz
    have h7 : ε' * ‖z‖ ≤ T * (ε' * ‖x‖) :=
      (mul_le_mul_of_nonneg_left hzx hε').trans (le_mul_of_one_le_left (mul_nonneg hε' (norm_nonneg _)) hT)
    have h8 := mul_le_mul_of_nonneg_left hBx hT0.le
    refine le_of_mul_le_mul_left ?_ hT0
    linarith only [h4, h5, h6, h7, h8]
  -- `z` is small
  have hz1 : lam * ‖z‖ ^ 2 ≤ (T / 4 + v + ε + ε') * ‖x‖ ^ 2 := by
    have h3 := h1 z hWz
    rw [re_inner_of_eigenvector hWz] at h3
    have h4 : (⟪z, B z⟫_ℂ).re ≤ ‖x‖ * ((v + ε') * ‖x‖) :=
      (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul hzx hBz (norm_nonneg _) (norm_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzx 2) hε
    linarith only [h3, h4, h5, hAz]
  -- the part of `x` with small `A`
  have hPx : ‖specLow A T x‖ ≤ 2 * ‖z‖ := by
    have hPA : A (specLow A T z) = specLow A T (A z) := DFunLike.congr_fun (commute_specLow (Commute.refl A) T).eq z
    have h3 : (T : ℂ) • specLow A T x = (T : ℂ) • specLow A T z + A (specLow A T z) := by
      rw [hPA, ← map_smul, ← map_smul, ← hFx, map_add]
    have h4 : ‖A (specLow A T z)‖ ≤ T * ‖specLow A T z‖ :=
      norm_apply_le_of_specLow_eq hA hT0.le (DFunLike.congr_fun hP.isIdempotentElem.eq z)
    have h5 := norm_add_le ((T : ℂ) • specLow A T z) (A (specLow A T z))
    rw [← h3, hnT, hnT] at h5
    have h6 := mul_le_mul_of_nonneg_left (norm_apply_le_of_isStarProjection hP z) hT0.le
    refine le_of_mul_le_mul_left ?_ hT0
    linarith only [h4, h5, h6]
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPx 2) hlam
  linarith only [h3, hz1]

end Rqc

end
