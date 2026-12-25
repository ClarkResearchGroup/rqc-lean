import RqcLean.Entropy.Factorization.BlockFactor
import RqcLean.Entropy.BkmPath
import RqcLean.Entropy.Frenkel

/-!
# Relative entropy to a conditional expectation from a channel close to it

Let `F` be a conditional expectation and `Φ` a trace-preserving linear map with `Φ ∘ F = F` and
`(1 − ε) F X ≤ Φ X ≤ (1 + ε) F X` for `X ≥ 0`. Then `D(ρ‖F ρ) ≤ (1 + O(√ε)) D(ρ‖Φ ρ)`. Compared with a
Hilbert–Schmidt contraction (`TwoLayers.lean`) no bound `ρ ≤ C · F ρ` is needed. This is a form of Lemma 2.3 of
arXiv:2209.11684.

## Proof

Write `ω = F ρ`, `σ = Φ ρ`. The relative entropy is an integral of BKM norms along a segment,
`D(ρ‖ω) = ∫₀¹ (1 − t) ‖ρ − ω‖²_{ω_t} dt` with `ω_t = ω + t (ρ − ω)`, and `σ_t ≤ (1 + ε) ω_t`. Split
`ρ − ω = (ρ − σ) + (σ − ω)`. The first part gives `D(ρ‖σ)`. For the second, `ω_t ≥ (1 − t) ω` and
`‖σ − ω‖²_ω ≤ 2 (1 + ε) D(σ‖ω)`, and `D(σ‖ω) ≤ 2ε D(ρ‖ω)` by convexity and data processing, because
`Φ = (1 − 2ε) F + 2ε Ψ` with a positive trace-preserving `Ψ` that fixes `ω`.

## Main results

* `Drel_map_condExp_le`: `D(Φ ρ‖F ρ) ≤ 2ε D(ρ‖F ρ)`;
* **`Drel_condExp_le_of_sandwich`**: `(1 − 4ε (1 + ε)(1 + 1/s)) D(ρ‖F ρ) ≤ (1 + s)(1 + ε) D(ρ‖Φ ρ)` for every `s > 0`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open Rqc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- `‖X + Y‖²_ω ≤ (1 + s) ‖X‖²_ω + (1 + 1/s) ‖Y‖²_ω`. -/
theorem bkm_add_le_weighted {ω : Mat} (hω : ω.PosDef) (X Y : Mat) {s : ℝ} (hs : 0 < s) :
    bkm ω (X + Y) ≤ (1 + s) * bkm ω X + (1 + 1 / s) * bkm ω Y := by
  have h1 := bkm_add_smul hω X Y 1
  have h2 := bkm_nonneg hω (X + (-(1 / s)) • Y)
  rw [bkm_add_smul hω] at h2
  rw [one_smul] at h1
  have h3 := mul_nonneg hs.le h2
  have e : s * (bkm ω X + 2 * -(1 / s) * bkmInner ω X Y + (-(1 / s)) ^ 2 * bkm ω Y) =
      s * bkm ω X - 2 * bkmInner ω X Y + 1 / s * bkm ω Y := by
    field_simp
    ring
  rw [e] at h3
  rw [h1]
  linarith

variable {F Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {ε : ℝ}

/-- `D(Φ ρ‖F ρ) ≤ 2ε D(ρ‖F ρ)` if `Φ` is trace-preserving, fixes the range of `F` and `Φ X ≥ (1 − ε) F X` for `X ≥ 0`. -/
theorem Drel_map_condExp_le (hF : IsCondExp F) (htr : ∀ X, (Φ X).trace = X.trace) (hΦF : ∀ X, Φ (F X) = F X)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hlow : ∀ X : Mat, X.PosSemidef → (Φ X - (1 - ε) • F X).PosSemidef) {ρ : Mat}
    (hρ : ρ.PosDef) : Drel (Φ ρ) (F ρ) ≤ 2 * ε * Drel ρ (F ρ) := by
  have hω := hF.posDef hρ
  have hc : 0 ≤ (2 * ε)⁻¹ := by positivity
  set Ψ : Mat →ₗ[ℂ] Mat := (((2 * ε)⁻¹ : ℝ) : ℂ) • (Φ - ((1 - 2 * ε : ℝ) : ℂ) • F) with hΨ
  have hΨa : ∀ X, Ψ X = (2 * ε)⁻¹ • ((Φ X - (1 - ε) • F X) + ε • F X) := fun X => by
    rw [hΨ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, ← real_smul_eq, ← real_smul_eq]
    module
  have hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef := fun X hX => by
    rw [hΨa]
    exact ((hlow X hX).add ((hF.posSemidef X hX).smul hε.le)).smul hc
  have hΨtr : ∀ X, (Ψ X).trace = X.trace := fun X => by
    rw [hΨ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, trace_smul, trace_sub, trace_smul, htr,
      hF.trace, smul_eq_mul, smul_eq_mul]
    have h2 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    push_cast
    field_simp
    ring
  have hΨρ : (Ψ ρ).PosDef := by
    rw [hΨa]
    exact ((hω.smul hε).posSemidef_add (hlow ρ hρ.posSemidef)).smul (by positivity)
  have hΨω : Ψ (F ρ) = F ρ := by
    rw [hΨa, hΦF, hF.idem, show F ρ - (1 - ε) • F ρ + ε • F ρ = (2 * ε) • F ρ by module, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have h1 := Drel_map_le Ψ hpos hΨtr hρ hω hΨρ (by rw [hΨω]; exact hω)
  rw [hΨω] at h1
  have h2 := Drel_convex_comb_le hω hΨρ hω hω (a := 1 - 2 * ε) (b := 2 * ε) (by linarith) (by linarith) (by ring)
  have e1 : (1 - 2 * ε) • F ρ + (2 * ε) • Ψ ρ = Φ ρ := by
    rw [hΨa, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    module
  have e2 : (1 - 2 * ε) • F ρ + (2 * ε) • F ρ = F ρ := by module
  rw [e1, e2, Drel_self, mul_zero, zero_add] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))

/-- **Entropy to a conditional expectation from a channel close to it.** -/
theorem Drel_condExp_le_of_sandwich (hF : IsCondExp F) (htr : ∀ X, (Φ X).trace = X.trace)
    (hΦF : ∀ X, Φ (F X) = F X) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hlow : ∀ X : Mat, X.PosSemidef → (Φ X - (1 - ε) • F X).PosSemidef) {ρ : Mat} (hρ : ρ.PosDef)
    (hup : ((1 + ε) • F ρ - Φ ρ).PosSemidef) {s : ℝ} (hs : 0 < s) :
    (1 - 4 * ε * (1 + ε) * (1 + 1 / s)) * Drel ρ (F ρ) ≤ (1 + s) * (1 + ε) * Drel ρ (Φ ρ) := by
  have hω := hF.posDef hρ
  have hσ : (Φ ρ).PosDef := by
    have h := (hω.smul (show (0 : ℝ) < 1 - ε by linarith)).posSemidef_add (hlow ρ hρ.posSemidef)
    rwa [sub_add_cancel] at h
  have h2 := Drel_map_condExp_le hF htr hΦF hε hε2 hlow hρ
  set ω := F ρ with hωd
  set σ := Φ ρ with hσd
  obtain ⟨i1, e1⟩ := Drel_eq_integral_bkm hρ hω (by rw [hωd, hF.trace])
  obtain ⟨i2, e2⟩ := Drel_eq_integral_bkm hρ hσ (by rw [hσd, htr])
  have h3 : bkm ω (σ - ω) ≤ 2 * (1 + ε) * Drel σ ω :=
    bkm_sub_le_Drel hσ hω (by rw [hσd, hωd, htr, hF.trace]) (by linarith) hup
  -- the two integrands
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) * bkm (ω + t • (ρ - ω)) (ρ - ω) ≤
      (1 + s) * (1 + ε) * ((1 - t) * bkm (σ + t • (ρ - σ)) (ρ - σ)) + (1 + 1 / s) * bkm ω (σ - ω) := by
    intro t ht
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hωt := posDef_path hρ hω ht
    have hσt := posDef_path hρ hσ ht
    have hZ := bkm_nonneg hω (σ - ω)
    have a1 := bkm_add_le_weighted hωt (ρ - σ) (σ - ω) hs
    rw [sub_add_sub_cancel] at a1
    have a2 : bkm (ω + t • (ρ - ω)) (ρ - σ) ≤ (1 + ε) * bkm (σ + t • (ρ - σ)) (ρ - σ) := by
      refine bkm_le_mul_of_le hσt hωt (by linarith) ?_ _
      have e : (1 + ε) • (ω + t • (ρ - ω)) - (σ + t • (ρ - σ)) = (1 - t) • ((1 + ε) • ω - σ) + (t * ε) • ρ := by
        module
      rw [e]
      exact (hup.smul ht1).add (hρ.posSemidef.smul (mul_nonneg ht.1 hε.le))
    have a3 : (1 - t) * bkm (ω + t • (ρ - ω)) (σ - ω) ≤ bkm ω (σ - ω) := by
      rcases ht1.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
        exact hZ
      · have h := bkm_le_mul_of_le hω hωt (inv_pos.2 h0) (by
          have e : (1 - t)⁻¹ • (ω + t • (ρ - ω)) - ω = ((1 - t)⁻¹ * t) • ρ := by
            have : (1 - t)⁻¹ • (ω + t • (ρ - ω)) = ((1 - t)⁻¹ * (1 - t)) • ω + ((1 - t)⁻¹ * t) • ρ := by module
            rw [this, inv_mul_cancel₀ h0.ne', one_smul, add_sub_cancel_left]
          rw [e]
          exact hρ.posSemidef.smul (mul_nonneg (inv_pos.2 h0).le ht.1)) (σ - ω)
        rwa [← div_eq_inv_mul, le_div_iff₀' h0] at h
    have b1 := mul_le_mul_of_nonneg_left a1 ht1
    have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ (1 - t) * (1 + s) from mul_nonneg ht1 (by linarith))
    have b3 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1 + 1 / s by positivity)
    linarith
  have hint := intervalIntegral.integral_mono_on zero_le_one i1
    ((i2.const_mul ((1 + s) * (1 + ε))).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (i2.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    ← e1, ← e2, intervalIntegral.integral_const, sub_zero, one_smul] at hint
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith)))
    (show 0 ≤ 1 + 1 / s by positivity)
  linarith

end StrongKDesign

end
