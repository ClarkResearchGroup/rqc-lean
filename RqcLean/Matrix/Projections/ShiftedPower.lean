import RqcLean.Matrix.Projections.SpectralStep
import RqcLean.Matrix.Projections.WeightedChain

/-!
# Negative powers of `L + A` between two copies of a projection

Let `A, B ≥ 0` be commuting operators on a finite-dimensional Hilbert space, and `E` an orthogonal projection that
commutes with `B`. Suppose that `E (L + A)^(-t) E ≤ c (L + B)^(-t) E`: on the range of `E`, a small `A` implies a small
`B`. This file derives two consequences.

## Main results

* `conj_shiftRpow_le_of_le`: the same inequality for every exponent `0 ≤ r ≤ t`, with the constant `c^(r/t)`;
* **`norm_sq_mul_specLow_mul_le`**: the operator `E 1(A ≤ τ) 1(B > w)` has squared norm at most
  `c L^r ((1 + τ) / (1 + w))^r`.

Both sides of all inequalities commute with one of the operators, so they are checked on its eigenvectors
(`re_inner_le_of_eigenvectors`). The first result uses the tangent line `x^θ ≤ θ λ^(θ-1) x + (1 - θ) λ^θ`.
-/

noncomputable section

namespace Rqc

open scoped InnerProductSpace

/-- The concave function `x^θ` lies below its tangent line at `lam`. -/
theorem rpow_le_tangent {x lam θ : ℝ} (hx : 0 ≤ x) (hl : 0 < lam) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    x ^ θ ≤ θ * lam ^ (θ - 1) * x + (1 - θ) * lam ^ θ := by
  have h := Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.2 h1) (div_nonneg hx hl.le) zero_le_one
    (by ring : θ + (1 - θ) = 1)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hx hl.le, div_le_iff₀ (Real.rpow_pos_of_pos hl θ)] at h
  rw [Real.rpow_sub_one hl.ne']
  refine h.trans_eq ?_
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {A B E S T : H →L[ℂ] H} {L : ℝ}

/-- The quadratic form of an operator at an eigenvector. -/
theorem re_inner_of_eigenvector {c : ℝ} {y : H} (h : A y = (c : ℂ) • y) : (⟪y, A y⟫_ℂ).re = c * ‖y‖ ^ 2 := by
  rw [h, inner_smul_right, Complex.re_ofReal_mul,
    show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- The eigenvalues of a nonnegative operator are nonnegative. -/
theorem eigenvalue_nonneg_of_nonneg (hA : 0 ≤ A) {c : ℝ} {y : H} (h0 : y ≠ 0) (h : A y = (c : ℂ) • y) : 0 ≤ c := by
  have h1 : 0 ≤ (⟪y, A y⟫_ℂ).re := (ContinuousLinearMap.nonneg_iff_isPositive.1 hA).re_inner_nonneg_right y
  rw [re_inner_of_eigenvector h] at h1
  exact nonneg_of_mul_nonneg_left h1 (pow_pos (norm_pos_iff.2 h0) 2)

variable [FiniteDimensional ℂ H]

/-- Two operators that commute with `A` are compared on the eigenvectors of `A`. -/
theorem re_inner_le_of_eigenvectors (hA : IsSelfAdjoint A) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hSA : Commute S A) (hTA : Commute T A)
    (h : ∀ (c : ℝ) (y : H), y ≠ 0 → A y = (c : ℂ) • y → (⟪y, S y⟫_ℂ).re ≤ (⟪y, T y⟫_ℂ).re) (y : H) :
    (⟪y, S y⟫_ℂ).re ≤ (⟪y, T y⟫_ℂ).re :=
  re_inner_le_of_le (le_of_joint_eigenvectors hS hT hA hA (Commute.refl A) hSA hSA hTA hTA
    fun c _ y h0 hy _ => h c y h0 hy) y

/-- **Smaller exponents.** If `E (L + A)^(-t) E ≤ c (L + B)^(-t) E`, then the same holds for every exponent
`0 ≤ r ≤ t`, with the constant `c^(r/t)`. -/
theorem conj_shiftRpow_le_of_le (hL : 0 < L) (hE : IsStarProjection E) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : Commute A B)
    (hEB : Commute E B) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (h : E * shiftRpow L A (-t) * E ≤ c • (shiftRpow L B (-t) * E)) {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    E * shiftRpow L A (-r) * E ≤ c ^ (r / t) • (shiftRpow L B (-r) * E) := by
  have hEs := hE.isSelfAdjoint
  have hBs := IsSelfAdjoint.of_nonneg hB
  have hAs := IsSelfAdjoint.of_nonneg hA
  have hcE : Commute (shiftRpow L B (-r)) E := (commute_shiftRpow hEB _).symm
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hap : ∀ y, E (E y) = E y := fun y => DFunLike.congr_fun hEE y
  have hsym : ∀ y z, ⟪E y, z⟫_ℂ = ⟪y, E z⟫_ℂ := fun y z => hEs.isSymmetric y z
  have hl : IsSelfAdjoint (E * shiftRpow L A (-r) * E) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hEs.star_eq, (isSelfAdjoint_shiftRpow A (-r)).star_eq, mul_assoc]
  refine le_of_joint_eigenvectors (V := E) (W := B) hl
    ((IsSelfAdjoint.all _).smul (((isSelfAdjoint_shiftRpow _ _).commute_iff hEs).1 hcE)) hEs hBs hEB ?_ ?_ ?_ ?_ ?_
  · change E * shiftRpow L A (-r) * E * E = E * (E * shiftRpow L A (-r) * E)
    rw [mul_assoc _ E E, hEE, ← mul_assoc, ← mul_assoc, hEE]
  · exact (hEB.mul_left (commute_shiftRpow hAB.symm _).symm).mul_left hEB
  · exact (hcE.mul_left (Commute.refl E)).smul_left _
  · exact ((commute_shiftRpow (Commute.refl B) _).symm.mul_left hEB).smul_left _
  intro v w ψ hψ0 hψ hψB
  have hw := eigenvalue_nonneg_of_nonneg hB hψ0 hψB
  -- the eigenvalue `v` of the projection is `0` or `1`
  have hv : v = 0 ∨ v = 1 := by
    have h1 : ((v * v - v : ℝ) : ℂ) • ψ = 0 := by
      have h2 := hap ψ
      rw [hψ, map_smul, hψ, smul_smul] at h2
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_mul, h2, sub_self]
    have h3 : v * (v - 1) = 0 := by
      have h4 := Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hψ0)
      linear_combination h4
    exact (mul_eq_zero.1 h3).imp_right sub_eq_zero.1
  rcases hv with rfl | rfl
  · have h1 : E ψ = 0 := by rw [hψ, Complex.ofReal_zero, zero_smul]
    have h2 : (E * shiftRpow L A (-r) * E) ψ = 0 := by
      change E (shiftRpow L A (-r) (E ψ)) = 0
      rw [h1, map_zero, map_zero]
    have h3 : (c ^ (r / t) • (shiftRpow L B (-r) * E)) ψ = 0 := by
      change ((c ^ (r / t) : ℝ) : ℂ) • shiftRpow L B (-r) (E ψ) = 0
      rw [h1, map_zero, smul_zero]
    rw [h2, h3]
  · have h1 : E ψ = ψ := by rw [hψ, Complex.ofReal_one, one_smul]
    -- both sides without `E`
    have hleft : ∀ s : ℝ, ⟪ψ, (E * shiftRpow L A s * E) ψ⟫_ℂ = ⟪ψ, shiftRpow L A s ψ⟫_ℂ := fun s => by
      change ⟪ψ, E (shiftRpow L A s (E ψ))⟫_ℂ = _
      rw [h1, ← hsym, h1]
    have hright : ∀ a s : ℝ, (⟪ψ, (a • (shiftRpow L B s * E)) ψ⟫_ℂ).re = a * (L + w) ^ s * ‖ψ‖ ^ 2 := fun a s => by
      refine re_inner_of_eigenvector ?_
      change ((a : ℝ) : ℂ) • shiftRpow L B s (E ψ) = _
      rw [h1, shiftRpow_apply_of_eigenvector hL hB hψB, smul_smul, Complex.ofReal_mul]
    have hLw : 0 < L + w := add_pos_of_pos_of_nonneg hL hw
    have h2 := re_inner_le_of_le h ψ
    rw [hleft, hright] at h2
    rw [hleft, hright]
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = c * (L + w) ^ (-t) := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by
      rw [hlam]
      exact mul_pos hc (Real.rpow_pos_of_pos hLw _)
    rw [← hlam] at h2
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = r / t := ⟨_, rfl⟩
    have hθ0 : 0 ≤ θ := by
      rw [hθ]
      exact div_nonneg hr ht.le
    have hθ1 : θ ≤ 1 := by
      rw [hθ]
      exact (div_le_one ht).2 hrt
    have hθt : -t * θ = -r := by
      rw [hθ]
      field_simp
    have hlamθ : c ^ (r / t) * (L + w) ^ (-r) = lam ^ θ := by
      rw [hlam, Real.mul_rpow hc.le (Real.rpow_nonneg hLw.le _), ← Real.rpow_mul hLw.le, hθt, hθ]
    rw [hlamθ]
    -- the tangent line at `lam`
    obtain ⟨a, ha⟩ : ∃ a, a = θ * lam ^ (θ - 1) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by
      rw [ha]
      exact mul_nonneg hθ0 (Real.rpow_nonneg hlam0.le _)
    obtain ⟨b, hb⟩ : ∃ b, b = (1 - θ) * lam ^ θ := ⟨_, rfl⟩
    have hform : ∀ y : H, (⟪y, (a • shiftRpow L A (-t) + b • (1 : H →L[ℂ] H)) y⟫_ℂ).re =
        a * (⟪y, shiftRpow L A (-t) y⟫_ℂ).re + b * ‖y‖ ^ 2 := fun y => by
      change (⟪y, ((a : ℝ) : ℂ) • shiftRpow L A (-t) y + ((b : ℝ) : ℂ) • y⟫_ℂ).re = _
      rw [inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y]
    have h3 := re_inner_le_of_eigenvectors (S := shiftRpow L A (-r))
      (T := a • shiftRpow L A (-t) + b • (1 : H →L[ℂ] H)) hAs (isSelfAdjoint_shiftRpow A (-r))
      (((IsSelfAdjoint.all a).smul (isSelfAdjoint_shiftRpow A (-t))).add
        ((IsSelfAdjoint.all b).smul (IsSelfAdjoint.one (H →L[ℂ] H))))
      (commute_shiftRpow (Commute.refl A) _).symm
      (((commute_shiftRpow (Commute.refl A) _).symm.smul_left a).add_left ((Commute.one_left A).smul_left b))
      (fun u y hy0 hy => by
        have hu := eigenvalue_nonneg_of_nonneg hA hy0 hy
        have hLu : 0 < L + u := add_pos_of_pos_of_nonneg hL hu
        rw [hform, re_inner_of_eigenvector (shiftRpow_apply_of_eigenvector hL hA hy _),
          re_inner_of_eigenvector (shiftRpow_apply_of_eigenvector hL hA hy _)]
        have h4 := rpow_le_tangent (Real.rpow_nonneg hLu.le (-t)) hlam0 hθ0 hθ1
        rw [← Real.rpow_mul hLu.le, hθt, ← ha, ← hb] at h4
        have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y‖)
        linarith only [h5]) ψ
    rw [hform] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 ha0
    have h5 : a * lam + b = lam ^ θ := by
      rw [ha, hb, Real.rpow_sub_one hlam0.ne']
      linear_combination θ * div_mul_cancel₀ (lam ^ θ) hlam0.ne'
    rw [← h5]
    linarith only [h3, h4]

/-- **From powers to spectral projections.** If `E (L + A)^(-r) E ≤ c (L + B)^(-r) E`, then `E` maps vectors with
`A ≤ τ` almost to vectors with `B ≤ w`, if `w` is much larger than `τ`. -/
theorem norm_sq_mul_specLow_mul_le (hL : 1 ≤ L) (hE : IsStarProjection E) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : Commute A B)
    (hEB : Commute E B) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : E * shiftRpow L A (-r) * E ≤ c • (shiftRpow L B (-r) * E)) {τ w : ℝ} (hτ : 0 ≤ τ) (hw : 0 ≤ w) :
    ‖E * specLow A τ * (1 - specLow B w)‖ ^ 2 ≤ c * L ^ r * ((1 + τ) / (1 + w)) ^ r := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hEs := hE.isSelfAdjoint
  have hAs := IsSelfAdjoint.of_nonneg hA
  have hBs := IsSelfAdjoint.of_nonneg hB
  have hQA := isStarProjection_specLow hAs τ
  have hQB := isStarProjection_specLow hBs w
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hLτ : 0 < L + τ := by linarith only [hL0, hτ]
  have hLw : 0 < L + w := by linarith only [hL0, hw]
  have h1τ : 0 < 1 + τ := by linarith only [hτ]
  have h1w : 0 < 1 + w := by linarith only [hw]
  obtain ⟨K, hK⟩ : ∃ K, K = c * L ^ r * ((1 + τ) / (1 + w)) ^ r := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hL0.le _)) (Real.rpow_nonneg (div_pos h1τ h1w).le _)
  -- the adjoint, with `E` moved to the front
  have hadj : star (E * specLow A τ * (1 - specLow B w)) = specLow A τ * (E * (1 - specLow B w)) := by
    have c1 : Commute (specLow A τ) (1 - specLow B w) :=
      (Commute.one_right _).sub_right (commute_specLow (commute_specLow hAB.symm τ).symm w)
    have c2 : Commute E (1 - specLow B w) := (Commute.one_right _).sub_right (commute_specLow hEB w)
    rw [star_mul, star_mul, hQB.one_sub.isSelfAdjoint.star_eq, hQA.isSelfAdjoint.star_eq, hEs.star_eq, ← mul_assoc,
      ← c1.eq, mul_assoc, ← c2.eq]
  have key : ∀ y : H, ‖specLow A τ (E ((1 - specLow B w) y))‖ ^ 2 ≤ K * ‖y‖ ^ 2 := by
    intro y
    obtain ⟨u, hu⟩ : ∃ u, u = E ((1 - specLow B w) y) := ⟨_, rfl⟩
    rw [← hu]
    have hEu : E u = u := by
      rw [hu]
      exact DFunLike.congr_fun hEE _
    have hQu : specLow B w u = 0 := by
      have h1 : specLow B w * (E * (1 - specLow B w)) = 0 := by
        rw [← mul_assoc, (commute_specLow hEB w).symm.eq, mul_assoc, mul_sub, mul_one, hQB.isIdempotentElem.eq,
          sub_self, mul_zero]
      rw [hu]
      exact DFunLike.congr_fun h1 y
    have hnu : ‖u‖ ≤ ‖y‖ := by
      rw [hu]
      exact (norm_apply_le_of_isStarProjection hE _).trans (norm_apply_le_of_isStarProjection hQB.one_sub y)
    -- a power of `L + A` in place of the projection
    have h1 : (⟪u, specLow A τ u⟫_ℂ).re ≤ (L + τ) ^ r * (⟪u, shiftRpow L A (-r) u⟫_ℂ).re := by
      have h2 := re_inner_le_of_eigenvectors (S := specLow A τ) (T := (L + τ) ^ r • shiftRpow L A (-r)) hAs
        hQA.isSelfAdjoint ((IsSelfAdjoint.all _).smul (isSelfAdjoint_shiftRpow A (-r)))
        (commute_specLow (Commute.refl A) τ).symm ((commute_shiftRpow (Commute.refl A) _).symm.smul_left _)
        (fun v z hz0 hz => by
          have hv := eigenvalue_nonneg_of_nonneg hA hz0 hz
          have hLv : 0 < L + v := by linarith only [hL0, hv]
          have h3 : ((L + τ) ^ r • shiftRpow L A (-r)) z = (((L + τ) ^ r * (L + v) ^ (-r) : ℝ) : ℂ) • z := by
            change (((L + τ) ^ r : ℝ) : ℂ) • shiftRpow L A (-r) z = _
            rw [shiftRpow_apply_of_eigenvector hL0 hA hz, smul_smul, Complex.ofReal_mul]
          rw [re_inner_of_eigenvector h3]
          have h0 : 0 ≤ (L + τ) ^ r * (L + v) ^ (-r) :=
            mul_nonneg (Real.rpow_nonneg hLτ.le _) (Real.rpow_nonneg hLv.le _)
          by_cases hvτ : v ≤ τ
          · rw [specLow_apply_of_le hAs hz hvτ, show (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
            refine le_mul_of_one_le_left (sq_nonneg _) ?_
            rw [Real.rpow_neg hLv.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hLv r)]
            exact Real.rpow_le_rpow hLv.le (by linarith only [hvτ]) hr
          · rw [specLow_apply_of_lt hAs hz (not_le.1 hvτ), inner_zero_right, Complex.zero_re]
            exact mul_nonneg h0 (sq_nonneg _)) u
      refine h2.trans_eq ?_
      change (⟪u, (((L + τ) ^ r : ℝ) : ℂ) • shiftRpow L A (-r) u⟫_ℂ).re = _
      rw [inner_smul_right, Complex.re_ofReal_mul]
    -- the hypothesis at `u`
    have h2 : (⟪u, shiftRpow L A (-r) u⟫_ℂ).re ≤ c * (⟪u, shiftRpow L B (-r) u⟫_ℂ).re := by
      have h3 := re_inner_le_of_le h u
      have e1 : ⟪u, (E * shiftRpow L A (-r) * E) u⟫_ℂ = ⟪u, shiftRpow L A (-r) u⟫_ℂ := by
        change ⟪u, E (shiftRpow L A (-r) (E u))⟫_ℂ = _
        have h4 : ⟪E u, shiftRpow L A (-r) u⟫_ℂ = ⟪u, E (shiftRpow L A (-r) u)⟫_ℂ := hEs.isSymmetric _ _
        rw [hEu, ← h4, hEu]
      have e2 : (⟪u, (c • (shiftRpow L B (-r) * E)) u⟫_ℂ).re = c * (⟪u, shiftRpow L B (-r) u⟫_ℂ).re := by
        change (⟪u, ((c : ℝ) : ℂ) • shiftRpow L B (-r) (E u)⟫_ℂ).re = _
        rw [hEu, inner_smul_right, Complex.re_ofReal_mul]
      rwa [e1, e2] at h3
    -- `B > w` on `u`
    have h3 : (⟪u, shiftRpow L B (-r) u⟫_ℂ).re ≤ (L + w) ^ (-r) * ‖u‖ ^ 2 := by
      have h4 := re_inner_le_of_eigenvectors (S := shiftRpow L B (-r))
        (T := (L + w) ^ (-r) • (1 : H →L[ℂ] H) + specLow B w) hBs (isSelfAdjoint_shiftRpow B (-r))
        (((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one (H →L[ℂ] H))).add hQB.isSelfAdjoint)
        (commute_shiftRpow (Commute.refl B) _).symm
        (((Commute.one_left B).smul_left _).add_left (commute_specLow (Commute.refl B) w).symm)
        (fun v z hz0 hz => by
          have hv := eigenvalue_nonneg_of_nonneg hB hz0 hz
          have hLv : 0 < L + v := by linarith only [hL0, hv]
          rw [re_inner_of_eigenvector (shiftRpow_apply_of_eigenvector hL0 hB hz _)]
          by_cases hvw : v ≤ w
          · have h5 : ((L + w) ^ (-r) • (1 : H →L[ℂ] H) + specLow B w) z =
                (((L + w) ^ (-r) + 1 : ℝ) : ℂ) • z := by
              change (((L + w) ^ (-r) : ℝ) : ℂ) • z + specLow B w z = _
              rw [specLow_apply_of_le hBs hz hvw, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
            rw [re_inner_of_eigenvector h5]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have h6 : (L + v) ^ (-r) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL, hv]) (neg_nonpos.2 hr)
            linarith only [h6, Real.rpow_nonneg hLw.le (-r)]
          · have h5 : ((L + w) ^ (-r) • (1 : H →L[ℂ] H) + specLow B w) z = (((L + w) ^ (-r) : ℝ) : ℂ) • z := by
              change (((L + w) ^ (-r) : ℝ) : ℂ) • z + specLow B w z = _
              rw [specLow_apply_of_lt hBs hz (not_le.1 hvw), add_zero]
            rw [re_inner_of_eigenvector h5]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hLw (by linarith only [not_le.1 hvw])
              (neg_nonpos.2 hr)) (sq_nonneg _)) u
      refine h4.trans_eq ?_
      refine re_inner_of_eigenvector ?_
      change (((L + w) ^ (-r) : ℝ) : ℂ) • u + specLow B w u = _
      rw [hQu, add_zero]
    have h4 : (L + τ) ^ r * (c * (L + w) ^ (-r)) ≤ K := by
      have h5 : (L + τ) ^ r ≤ L ^ r * (1 + τ) ^ r := by
        rw [← Real.mul_rpow hL0.le h1τ.le]
        refine Real.rpow_le_rpow hLτ.le ?_ hr
        linarith only [mul_nonneg (sub_nonneg.2 hL) hτ]
      have h6 : (L + w) ^ (-r) ≤ (1 + w) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos h1w (by linarith only [hL]) (neg_nonpos.2 hr)
      have h7 : K = L ^ r * (1 + τ) ^ r * (c * (1 + w) ^ (-r)) := by
        rw [hK, Real.div_rpow h1τ.le h1w.le, Real.rpow_neg h1w.le]
        ring
      rw [h7]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left h6 hc) (mul_nonneg hc (Real.rpow_nonneg hLw.le _))
        (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg h1τ.le _))
    have h5 : ‖specLow A τ u‖ ^ 2 = (⟪u, specLow A τ u⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner_of_isStarProjection hQA u]
      exact congrArg Complex.re (hQA.isSelfAdjoint.isSymmetric u u)
    rw [h5]
    calc (⟪u, specLow A τ u⟫_ℂ).re ≤ (L + τ) ^ r * (⟪u, shiftRpow L A (-r) u⟫_ℂ).re := h1
      _ ≤ (L + τ) ^ r * (c * ((L + w) ^ (-r) * ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hc)) (Real.rpow_nonneg hLτ.le _)
      _ = (L + τ) ^ r * (c * (L + w) ^ (-r)) * ‖u‖ ^ 2 := by ring
      _ ≤ K * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ ≤ K * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnu 2) hK0
  have hop : ‖E * specLow A τ * (1 - specLow B w)‖ ≤ √K := by
    rw [← norm_star, hadj]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg K) fun y => ?_
    change ‖specLow A τ (E ((1 - specLow B w) y))‖ ≤ _
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg y))
    rw [mul_pow, Real.sq_sqrt hK0]
    exact key y
  rw [← hK]
  calc _ ≤ √K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = K := Real.sq_sqrt hK0

end Rqc

end
