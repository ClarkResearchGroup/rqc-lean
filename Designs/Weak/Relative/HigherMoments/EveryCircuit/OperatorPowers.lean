import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Designs.Weak.Relative.HigherMoments.EveryCircuit.CommutingPowers

/-!
# Powers of operators between contractions

Facts on powers of nonnegative operators on a Hilbert space that the proof for every fixed circuit uses. Nothing here
refers to circuits.

## Main results

* **`sum_conj_rpow_le`** (Hansen's inequality for two contractions): if `K₁* K₁ + K₂* K₂ ≤ 1` and `0 ≤ θ ≤ 1`, then
  `K₁* A₁^θ K₁ + K₂* A₂^θ K₂ ≤ (K₁* A₁ K₁ + K₂* A₂ K₂)^θ`.
* `rpow_shiftRpow`: `((L + A)^s)^θ = (L + A)^(s θ)`.
* `conj_shiftRpow_le_of_conj_le`: `E A E ≤ B E` implies `E (L + A)^r E ≤ (L + B)^r E` for `0 ≤ r ≤ 1`, if `B` commutes
  with `A` and `E`.
* **`shiftRpow_mul_proj_le`**: from `E (L + A)^(-r) E ≤ c (L + B)^(-r) E` to `(L + B)^r E ≤ c (L + A)^r F`, for a
  projection `F ≥ E`. The sign of `r` is arbitrary.

**Proofs.** Hansen's inequality is proved in any C⋆-algebra (`star_mul_rpow_mul_add_le`). Mathlib writes `a^θ`,
`0 < θ < 1`, as an integral over `t > 0` of `t^θ (t⁻¹ - (t + a)⁻¹)`, for a measure that does not depend on `a`
(`CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁`), so one value of `t` suffices. There, with
`M = ∑ Kᵢ* Aᵢ Kᵢ`, `D = 1 - ∑ Kᵢ* Kᵢ ≥ 0` and `S = (t + M)⁻¹`, the claim is
`0 ≤ ∑ Kᵢ* (t + Aᵢ)⁻¹ Kᵢ - S + t⁻¹ D`. The right side equals
`∑ Yᵢ* (t + Aᵢ)⁻¹ Yᵢ + t⁻¹ (1 - t S) D (1 - t S)` with `Yᵢ = Kᵢ - (t + Aᵢ) Kᵢ S` (`resolvent_identity`).

`conj_shiftRpow_le_of_conj_le` is Hansen's inequality for the contractions `E` and `1 - E` and the operators `L + A` and
`L + B`, followed by the operator monotonicity of `a ↦ a^r`. For the last result let `Z = (L + B)^r E` and
`W = (L + A)^r F`. Then `0 ≤ (c W - Z) (L + A)^(-r) (c W - Z) ≤ c (c W - Z)`; this is the case `c > 0`, and for `c = 0`
the hypothesis implies `E = 0`.
-/

noncomputable section

namespace Rqc

section CStar

open MeasureTheory Set Real
open scoped NNReal

/-- The algebraic identity behind Hansen's inequality for the resolvents `Rᵢ = Gᵢ⁻¹` and `S = G⁻¹`. -/
theorem resolvent_identity {R : Type*} [Ring R] [Algebra ℝ R] {L₁ L₂ K₁ K₂ G₁ G₂ G R₁ R₂ S D : R} {t : ℝ} (ht : t ≠ 0)
    (h₁ : R₁ * G₁ = 1) (h₁' : G₁ * R₁ = 1) (h₂ : R₂ * G₂ = 1) (h₂' : G₂ * R₂ = 1) (hS : S * G = 1)
    (hN : L₁ * K₁ + L₂ * K₂ = 1 - D) (hM : L₁ * G₁ * K₁ + L₂ * G₂ * K₂ = G - t • D) :
    L₁ * R₁ * K₁ + L₂ * R₂ * K₂ - S + t⁻¹ • D =
      (L₁ - S * L₁ * G₁) * R₁ * (K₁ - G₁ * K₁ * S) + (L₂ - S * L₂ * G₂) * R₂ * (K₂ - G₂ * K₂ * S) +
        t⁻¹ • ((1 - t • S) * D * (1 - t • S)) := by
  have e : ∀ {L K G R : R}, R * G = 1 → G * R = 1 →
      (L - S * L * G) * R * (K - G * K * S) = L * R * K - L * K * S - S * (L * K) + S * (L * G * K) * S := by
    intro L K G R h h'
    calc (L - S * L * G) * R * (K - G * K * S)
        = L * R * K - L * (R * G) * K * S - S * L * (G * R) * K + S * L * (G * R) * G * K * S := by noncomm_ring
      _ = _ := by
        rw [h, h']
        noncomm_ring
  have e3 : t⁻¹ • ((1 - t • S) * D * (1 - t • S)) = t⁻¹ • D - D * S - S * D + t • (S * D * S) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, inv_smul_smul₀ ht]
    abel
  have e4 : S * (L₁ * G₁ * K₁) * S + S * (L₂ * G₂ * K₂) * S = S - t • (S * D * S) := by
    rw [← add_mul, ← mul_add, hM, mul_sub, sub_mul, hS, one_mul, mul_smul_comm, smul_mul_assoc]
  have e5 : L₁ * K₁ * S + L₂ * K₂ * S = S - D * S := by rw [← add_mul, hN, sub_mul, one_mul]
  have e6 : S * (L₁ * K₁) + S * (L₂ * K₂) = S - S * D := by rw [← mul_add, hN, mul_sub, mul_one]
  rw [e h₁ h₁', e h₂ h₂', e3]
  linear_combination (norm := module) e5 + e6 - e4

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- The integrand of `a^p` in terms of the resolvent `(t + a)⁻¹`. -/
theorem exists_resolvent_rpowIntegrand {a : 𝒜} (ha : 0 ≤ a) {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    ∃ R : 𝒜, 0 ≤ R ∧ R * (t • (1 : 𝒜) + a) = 1 ∧ (t • (1 : 𝒜) + a) * R = 1 ∧
      cfcₙ (rpowIntegrand₀₁ p t) a = t ^ p • (t⁻¹ • (1 : 𝒜) - R) := by
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  have hpos : ∀ x ∈ spectrum ℝ a, 0 < t + x := fun x hx =>
    add_pos_of_pos_of_nonneg ht (spectrum_nonneg_of_nonneg ha hx)
  have hc : ContinuousOn (fun x : ℝ => t + x) (spectrum ℝ a) := (continuous_const.add continuous_id).continuousOn
  have hi : ContinuousOn (fun x : ℝ => (t + x)⁻¹) (spectrum ℝ a) := hc.inv₀ fun x hx => (hpos x hx).ne'
  have h1 : cfc (fun x : ℝ => t + x) a = t • (1 : 𝒜) + a := by
    rw [cfc_const_add t (fun x : ℝ => x) a continuousOn_id hsa, cfc_id' ℝ a hsa, Algebra.algebraMap_eq_smul_one]
  refine ⟨cfc (fun x : ℝ => (t + x)⁻¹) a, cfc_nonneg fun x hx => inv_nonneg.2 (hpos x hx).le, ?_, ?_, ?_⟩
  · rw [← h1, ← cfc_mul _ _ a hi hc]
    exact (cfc_congr fun x hx => inv_mul_cancel₀ (hpos x hx).ne').trans (cfc_const_one ℝ a)
  · rw [← h1, ← cfc_mul _ _ a hc hi]
    exact (cfc_congr fun x hx => mul_inv_cancel₀ (hpos x hx).ne').trans (cfc_const_one ℝ a)
  · rw [cfcₙ_eq_cfc ((continuousOn_rpowIntegrand₀₁_Ici hp ht).mono fun x hx =>
      quasispectrum_nonneg_of_nonneg a ha x hx) rpowIntegrand₀₁_zero_right]
    change cfc (fun x : ℝ => t ^ p * (t⁻¹ - (t + x)⁻¹)) a = _
    rw [cfc_const_mul (t ^ p) (fun x : ℝ => t⁻¹ - (t + x)⁻¹) a (continuousOn_const.sub hi),
      cfc_sub (fun _ : ℝ => t⁻¹) (fun x : ℝ => (t + x)⁻¹) a continuousOn_const hi, cfc_const _ a hsa,
      Algebra.algebraMap_eq_smul_one]

/-- Hansen's inequality for the integrand of `a^p`. -/
theorem conj_rpowIntegrand_le {a₁ a₂ k₁ k₂ : 𝒜} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (hk : star k₁ * k₁ + star k₂ * k₂ ≤ 1)
    {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    star k₁ * cfcₙ (rpowIntegrand₀₁ p t) a₁ * k₁ + star k₂ * cfcₙ (rpowIntegrand₀₁ p t) a₂ * k₂ ≤
      cfcₙ (rpowIntegrand₀₁ p t) (star k₁ * a₁ * k₁ + star k₂ * a₂ * k₂) := by
  obtain ⟨m, hm⟩ : ∃ m, m = star k₁ * a₁ * k₁ + star k₂ * a₂ * k₂ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact add_nonneg (star_left_conjugate_nonneg h₁ k₁) (star_left_conjugate_nonneg h₂ k₂)
  rw [← hm]
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - (star k₁ * k₁ + star k₂ * k₂) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact sub_nonneg.2 hk
  obtain ⟨R₁, hR₁, l₁, r₁, e₁⟩ := exists_resolvent_rpowIntegrand h₁ hp ht
  obtain ⟨R₂, hR₂, l₂, r₂, e₂⟩ := exists_resolvent_rpowIntegrand h₂ hp ht
  obtain ⟨S, hS, l, -, e⟩ := exists_resolvent_rpowIntegrand hm0 hp ht
  have hSs := IsSelfAdjoint.of_nonneg hS
  have hG : ∀ {a : 𝒜}, 0 ≤ a → IsSelfAdjoint (t • (1 : 𝒜) + a) := fun ha =>
    ((IsSelfAdjoint.all t).smul (IsSelfAdjoint.one 𝒜)).add (IsSelfAdjoint.of_nonneg ha)
  have key : 0 ≤ star k₁ * R₁ * k₁ + star k₂ * R₂ * k₂ - S + t⁻¹ • D := by
    rw [resolvent_identity ht.ne' l₁ r₁ l₂ r₂ l (by rw [hD, sub_sub_cancel]) (by
      rw [hD, hm]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      module)]
    have hY : ∀ {a k R : 𝒜}, 0 ≤ a → 0 ≤ R →
        0 ≤ (star k - S * star k * (t • (1 : 𝒜) + a)) * R * (k - (t • (1 : 𝒜) + a) * k * S) := by
      intro a k R ha hR
      have h := star_left_conjugate_nonneg hR (k - (t • (1 : 𝒜) + a) * k * S)
      rwa [star_sub, star_mul, star_mul, hSs.star_eq, (hG ha).star_eq, ← mul_assoc S] at h
    have hT : IsSelfAdjoint (1 - t • S) := (IsSelfAdjoint.one 𝒜).sub ((IsSelfAdjoint.all t).smul hSs)
    refine add_nonneg (add_nonneg (hY h₁ hR₁) (hY h₂ hR₂)) (smul_nonneg (inv_nonneg.2 ht.le) ?_)
    have h := star_left_conjugate_nonneg hD0 (1 - t • S)
    rwa [hT.star_eq] at h
  rw [e₁, e₂, e, ← sub_nonneg]
  have h : t ^ p • (t⁻¹ • (1 : 𝒜) - S) - (star k₁ * (t ^ p • (t⁻¹ • (1 : 𝒜) - R₁)) * k₁ +
      star k₂ * (t ^ p • (t⁻¹ • (1 : 𝒜) - R₂)) * k₂) =
      t ^ p • (star k₁ * R₁ * k₁ + star k₂ * R₂ * k₂ - S + t⁻¹ • D) := by
    rw [hD]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    module
  rw [h]
  exact smul_nonneg (Real.rpow_nonneg ht.le p) key

/-- **Hansen's inequality for two contractions**, in a C⋆-algebra. -/
theorem star_mul_rpow_mul_add_le {a₁ a₂ k₁ k₂ : 𝒜} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (hk : star k₁ * k₁ + star k₂ * k₂ ≤ 1) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    star k₁ * a₁ ^ θ * k₁ + star k₂ * a₂ ^ θ * k₂ ≤ (star k₁ * a₁ * k₁ + star k₂ * a₂ * k₂) ^ θ := by
  have hm : 0 ≤ star k₁ * a₁ * k₁ + star k₂ * a₂ * k₂ :=
    add_nonneg (star_left_conjugate_nonneg h₁ k₁) (star_left_conjugate_nonneg h₂ k₂)
  rcases h0.eq_or_lt with rfl | h0'
  · rw [CFC.rpow_zero _ h₁, CFC.rpow_zero _ h₂, CFC.rpow_zero _ hm, mul_one, mul_one]
    exact hk
  rcases h1.eq_or_lt with rfl | h1'
  · rw [CFC.rpow_one _ h₁, CFC.rpow_one _ h₂, CFC.rpow_one _ hm]
  obtain ⟨p, hp⟩ : ∃ p : ℝ≥0, (p : ℝ) = θ := ⟨⟨θ, h0⟩, rfl⟩
  subst hp
  have hp0 : 0 < p := NNReal.coe_pos.1 h0'
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ 𝒜 (p := p)
    ⟨hp0, NNReal.coe_lt_one.1 h1'⟩
  have hr : ∀ a : 𝒜, 0 ≤ a → a ^ (p : ℝ) = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ p t) a ∂μ := fun a ha =>
    (CFC.nnrpow_eq_rpow hp0).symm.trans (hμ a ha).2
  have hc : ∀ a k : 𝒜, 0 ≤ a →
      IntegrableOn (fun t => star k * cfcₙ (rpowIntegrand₀₁ p t) a * k) (Ioi 0) μ ∧
        star k * a ^ (p : ℝ) * k = ∫ t in Ioi 0, star k * cfcₙ (rpowIntegrand₀₁ p t) a * k ∂μ := fun a k ha => by
    refine ⟨(ContinuousLinearMap.mulLeftRight ℝ 𝒜 (star k) k).integrable_comp (hμ a ha).1, ?_⟩
    rw [hr a ha]
    exact ((ContinuousLinearMap.mulLeftRight ℝ 𝒜 (star k) k).integral_comp_comm (hμ a ha).1).symm
  obtain ⟨i₁, j₁⟩ := hc a₁ k₁ h₁
  obtain ⟨i₂, j₂⟩ := hc a₂ k₂ h₂
  rw [j₁, j₂, hr _ hm, ← integral_add i₁ i₂]
  refine integral_mono_ae (i₁.add i₂) (hμ _ hm).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact conj_rpowIntegrand_le h₁ h₂ hk ⟨h0', h1'⟩ ht

/-- The operator form of the Cauchy–Schwarz inequality `|⟨φ, ψ⟩|² ≤ ⟨φ, Q⁻¹ φ⟩ ⟨ψ, Q ψ⟩`: a bound for `Q⁻¹` between two
copies of a projection `E` is a bound for `P E` by `Q`. Here `P' = P⁻¹` and `Q' = Q⁻¹`. -/
theorem mul_le_smul_mul_of_conj_le {E F P P' Q Q' : 𝒜} (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E * F = E) (hP : IsSelfAdjoint P) (hQ : IsSelfAdjoint Q) (hQ' : 0 ≤ Q') (hPP : P * P' = 1)
    (hQQ : Q * Q' = 1) (hQQ' : Q' * Q = 1) (hEP : Commute E P) (hFQ : Commute F Q) {c : ℝ} (hc : 0 < c)
    (h : E * Q' * E ≤ c • (P' * E)) : P * E ≤ c • (Q * F) := by
  have hEs := hE.isSelfAdjoint
  have hFs := hF.isSelfAdjoint
  have hFE : F * E = E := by
    have h1 := congrArg star hEF
    rwa [star_mul, hEs.star_eq, hFs.star_eq] at h1
  have hZ : IsSelfAdjoint (P * E) := (hP.commute_iff hEs).1 hEP.symm
  have hW : IsSelfAdjoint (Q * F) := (hQ.commute_iff hFs).1 hFQ.symm
  have hX : IsSelfAdjoint (c • (Q * F) - P * E) := ((IsSelfAdjoint.all c).smul hW).sub hZ
  have h1 := star_left_conjugate_nonneg hQ' (c • (Q * F) - P * E)
  rw [hX.star_eq] at h1
  have e1 : Q * F * Q' * (Q * F) = Q * F := by
    calc Q * F * Q' * (Q * F) = Q * F * (Q' * Q) * F := by simp only [mul_assoc]
      _ = Q * F := by rw [hQQ', mul_one, mul_assoc, hF.isIdempotentElem.eq]
  have e2 : Q * F * Q' * (P * E) = P * E := by
    calc Q * F * Q' * (P * E) = F * (Q * Q') * (E * P) := by rw [← hFQ.eq, hEP.eq]; simp only [mul_assoc]
      _ = P * E := by rw [hQQ, mul_one, ← mul_assoc, hFE, hEP.eq]
  have e3 : P * E * Q' * (Q * F) = P * E := by
    calc P * E * Q' * (Q * F) = P * E * (Q' * Q) * F := by simp only [mul_assoc]
      _ = P * E := by rw [hQQ', mul_one, mul_assoc, hEF]
  have e4 : P * E * Q' * (P * E) ≤ c • (P * E) := by
    calc P * E * Q' * (P * E) = P * (E * Q' * E) * P := by simp only [mul_assoc]; rw [hEP.eq]
      _ ≤ P * (c • (P' * E)) * P := hP.conjugate_le_conjugate h
      _ = c • (P * E) := by
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hPP, one_mul, hEP.eq]
  have e5 : (c • (Q * F) - P * E) * Q' * (c • (Q * F) - P * E) =
      c • (c • (Q * F) - P * E) + (P * E * Q' * (P * E) - c • (P * E)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, e1, e2, e3]
    module
  rw [e5] at h1
  have h2 : 0 ≤ c • (c • (Q * F) - P * E) := h1.trans (add_le_of_nonpos_right (sub_nonpos.2 e4))
  have h3 := smul_nonneg (inv_nonneg.2 hc.le) h2
  rw [inv_smul_smul₀ hc.ne'] at h3
  exact sub_nonneg.1 h3

end CStar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A B E F : H →L[ℂ] H} {L : ℝ}

/-- **Hansen's inequality for two contractions.** -/
theorem sum_conj_rpow_le {A₁ A₂ K₁ K₂ : H →L[ℂ] H} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂)
    (hK : star K₁ * K₁ + star K₂ * K₂ ≤ 1) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    star K₁ * A₁ ^ θ * K₁ + star K₂ * A₂ ^ θ * K₂ ≤ (star K₁ * A₁ * K₁ + star K₂ * A₂ * K₂) ^ θ := by
  exact star_mul_rpow_mul_add_le h₁ h₂ hK h0 h1

/-- `(L + A)^1 = L + A`. -/
theorem shiftRpow_one (hA : 0 ≤ A) : shiftRpow L A 1 = algebraMap ℝ (H →L[ℂ] H) L + A := by
  have hs : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  unfold shiftRpow
  simp only [Real.rpow_one]
  rw [cfc_const_add L (fun x : ℝ => x) A continuousOn_id hs, cfc_id' ℝ A hs]

/-- Powers of powers of `L + A`. -/
theorem rpow_shiftRpow (hL : 0 < L) (hA : 0 ≤ A) (s θ : ℝ) : shiftRpow L A s ^ θ = shiftRpow L A (s * θ) := by
  have hpos : ∀ x ∈ spectrum ℝ A, 0 < L + x := fun x hx =>
    add_pos_of_pos_of_nonneg hL (spectrum_nonneg_of_nonneg hA hx)
  unfold shiftRpow
  rw [CFC.cfc_rpow (fun x hx => Real.rpow_pos_of_pos (hpos x hx) s) (continuousOn_shift_rpow hL hA s)
    (IsSelfAdjoint.of_nonneg hA)]
  exact cfc_congr fun x hx => (Real.rpow_mul (hpos x hx).le s θ).symm

/-- The powers with exponent in `[0, 1]` are concave: a bound between two copies of a projection passes to them. -/
theorem conj_shiftRpow_le_of_conj_le (hL : 0 < L) (hE : IsStarProjection E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : Commute A B) (hEB : Commute E B) (h : E * A * E ≤ B * E) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    E * shiftRpow L A r * E ≤ shiftRpow L B r * E := by
  have hEs := hE.isSelfAdjoint
  have hEE : E * E = E := hE.isIdempotentElem.eq
  have hE' : (1 - E) * (1 - E) = 1 - E := hE.one_sub.isIdempotentElem.eq
  have hEs' : star (1 - E) = 1 - E := hE.one_sub.isSelfAdjoint.star_eq
  have _ := hAB -- not needed in this proof
  -- the contractions are `E` and `1 - E`
  have h1 := sum_conj_rpow_le (K₁ := E) (K₂ := 1 - E) (zero_le_shiftRpow hL hA 1) (zero_le_shiftRpow hL hB 1)
    (by rw [hEs.star_eq, hEs', hEE, hE', add_sub_cancel]) hr hr1
  rw [hEs.star_eq, hEs', rpow_shiftRpow hL hA, rpow_shiftRpow hL hB, one_mul] at h1
  have h2 : E * shiftRpow L A 1 * E + (1 - E) * shiftRpow L B 1 * (1 - E) ≤ shiftRpow L B 1 := by
    rw [shiftRpow_one hA, shiftRpow_one hB]
    have hC : E * algebraMap ℝ (H →L[ℂ] H) L = algebraMap ℝ (H →L[ℂ] H) L * E := (Algebra.commutes L E).symm
    have e1 : E * (algebraMap ℝ (H →L[ℂ] H) L + A) * E = algebraMap ℝ (H →L[ℂ] H) L * E + E * A * E := by
      rw [mul_add, add_mul, hC, mul_assoc _ E E, hEE]
    have e2 : (1 - E) * (algebraMap ℝ (H →L[ℂ] H) L + B) * (1 - E) =
        (algebraMap ℝ (H →L[ℂ] H) L + B) * (1 - E) := by
      have h3 : (1 - E) * (algebraMap ℝ (H →L[ℂ] H) L + B) = (algebraMap ℝ (H →L[ℂ] H) L + B) * (1 - E) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, mul_add, add_mul, hC, hEB.eq]
      rw [h3, mul_assoc, hE']
    have e3 : algebraMap ℝ (H →L[ℂ] H) L * E + E * A * E + (algebraMap ℝ (H →L[ℂ] H) L + B) * (1 - E) =
        algebraMap ℝ (H →L[ℂ] H) L + B - (B * E - E * A * E) := by
      rw [mul_sub, mul_one, add_mul]
      abel
    rw [e1, e2, e3]
    exact sub_le_self _ (sub_nonneg.2 h)
  have h3 := h1.trans (CFC.rpow_le_rpow ⟨hr, hr1⟩ h2)
  rw [rpow_shiftRpow hL hB, one_mul] at h3
  -- the part between two copies of `E`
  have h4 := hEs.conjugate_le_conjugate h3
  have h5 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hEE, sub_self]
  have e4 : E * (E * shiftRpow L A r * E + (1 - E) * shiftRpow L B r * (1 - E)) * E = E * shiftRpow L A r * E := by
    calc _ = E * E * shiftRpow L A r * (E * E) + E * (1 - E) * shiftRpow L B r * (1 - E) * E := by noncomm_ring
      _ = _ := by rw [h5, hEE, zero_mul, zero_mul, zero_mul, add_zero]
  rwa [e4, (commute_shiftRpow hEB r).eq, mul_assoc _ E E, hEE] at h4

/-- **Inversion.** A bound for `(L + A)^(-r)` between two copies of `E` is a bound for `(L + B)^r E` by `(L + A)^r`,
restricted to any projection `F ≥ E` that commutes with `A`. -/
theorem shiftRpow_mul_proj_le (hL : 0 < L) (hE : IsStarProjection E) (hF : IsStarProjection F) (hEF : E * F = E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hEB : Commute E B) (hFA : Commute F A) {c r : ℝ} (hc : 0 ≤ c)
    (h : E * shiftRpow L A (-r) * E ≤ c • (shiftRpow L B (-r) * E)) :
    shiftRpow L B r * E ≤ c • (shiftRpow L A r * F) := by
  have inv : ∀ {T : H →L[ℂ] H}, 0 ≤ T → ∀ s, shiftRpow L T s * shiftRpow L T (-s) = 1 := fun hT s => by
    rw [← shiftRpow_add hL hT, add_neg_cancel, shiftRpow_zero hT]
  have inv' : ∀ s, shiftRpow L A (-s) * shiftRpow L A s = 1 := fun s => by
    rw [← shiftRpow_add hL hA, neg_add_cancel, shiftRpow_zero hA]
  rcases hc.eq_or_lt with rfl | hc
  · -- `c = 0`: then `E = 0`
    have h1 : E * shiftRpow L A (-r) * E ≤ 0 := h.trans_eq (zero_smul ℝ _)
    have h2 : star (shiftRpow L A (-(r / 2)) * E) * (shiftRpow L A (-(r / 2)) * E) = E * shiftRpow L A (-r) * E := by
      rw [show -r = -(r / 2) + -(r / 2) by ring, shiftRpow_add hL hA, star_mul, hE.isSelfAdjoint.star_eq,
        (isSelfAdjoint_shiftRpow A _).star_eq]
      simp only [mul_assoc]
    have h3 : shiftRpow L A (-(r / 2)) * E = 0 :=
      CStarRing.star_mul_self_eq_zero_iff _ |>.1 (le_antisymm (h2.trans_le h1) (star_mul_self_nonneg _))
    have h4 : E = 0 := by rw [← one_mul E, ← inv hA (r / 2), mul_assoc, h3, mul_zero]
    rw [h4, mul_zero]
    exact (zero_smul ℝ _).ge
  · exact mul_le_smul_mul_of_conj_le hE hF hEF (isSelfAdjoint_shiftRpow B r) (isSelfAdjoint_shiftRpow A r)
      (zero_le_shiftRpow hL hA (-r)) (inv hB r) (inv hA r) (inv' r) (commute_shiftRpow hEB r) (commute_shiftRpow hFA r)
      hc h

end Rqc

end
