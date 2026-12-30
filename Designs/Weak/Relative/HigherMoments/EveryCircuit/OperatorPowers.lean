import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import RqcLean.Matrix.Projections.ShiftedPower

/-!
# Powers of operators between contractions

Facts on powers of nonnegative operators on a finite-dimensional Hilbert space that the proof for every fixed circuit
uses. Nothing here refers to circuits.

## Main results

* **`sum_conj_rpow_le`** (Hansen's inequality for two contractions): if `K₁* K₁ + K₂* K₂ ≤ 1` and `0 ≤ θ ≤ 1`, then
  `K₁* A₁^θ K₁ + K₂* A₂^θ K₂ ≤ (K₁* A₁ K₁ + K₂* A₂ K₂)^θ`.
* `rpow_shiftRpow`: `((L + A)^s)^θ = (L + A)^(s θ)`.
* `conj_shiftRpow_le_of_conj_le`: `E A E ≤ B E` implies `E (L + A)^r E ≤ (L + B)^r E` for `0 ≤ r ≤ 1`, if `B` commutes
  with `A` and `E`.
* **`shiftRpow_mul_proj_le`**: from `E (L + A)^(-r) E ≤ c (L + B)^(-r) E` to `(L + B)^r E ≤ c (L + A)^r F`, for a
  projection `F ≥ E`. The sign of `r` is arbitrary.

**Proof ideas.** Mathlib has the operator monotonicity and concavity of `a ↦ a^θ` (`CFC.rpow_le_rpow`,
`CFC.concaveOn_rpow`) and the integral of resolvents (`CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁`), but
not Hansen's inequality. For one resolvent it follows from the variational formula
`⟨φ, A (A + t)⁻¹ φ⟩ t = min over η of ⟨φ - η, A (φ - η)⟩ + t ‖η‖²`: insert `φ = Kᵢ ψ` and `η = Kᵢ ξ` with
`ξ = t (M + t)⁻¹ ψ`, `M = ∑ Kᵢ* Aᵢ Kᵢ`, and use `∑ ‖Kᵢ ξ‖² ≤ ‖ξ‖²`. Then integrate; the measure does not depend on the
operator. The last result is the Cauchy–Schwarz inequality `|⟨φ, ψ⟩|² ≤ ⟨φ, (L + A)^(-r) φ⟩ ⟨ψ, (L + A)^r ψ⟩` for
`φ = (L + B)^r E ψ`.
-/

noncomputable section

namespace Rqc

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A B E F : H →L[ℂ] H} {L : ℝ}

/-- **Hansen's inequality for two contractions.** -/
theorem sum_conj_rpow_le {A₁ A₂ K₁ K₂ : H →L[ℂ] H} (h₁ : 0 ≤ A₁) (h₂ : 0 ≤ A₂)
    (hK : star K₁ * K₁ + star K₂ * K₂ ≤ 1) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    star K₁ * A₁ ^ θ * K₁ + star K₂ * A₂ ^ θ * K₂ ≤ (star K₁ * A₁ * K₁ + star K₂ * A₂ * K₂) ^ θ := by
  sorry

/-- Powers of powers of `L + A`. -/
theorem rpow_shiftRpow (hL : 0 < L) (hA : 0 ≤ A) (s θ : ℝ) : shiftRpow L A s ^ θ = shiftRpow L A (s * θ) := by
  sorry

/-- The powers with exponent in `[0, 1]` are concave: a bound between two copies of a projection passes to them. -/
theorem conj_shiftRpow_le_of_conj_le (hL : 0 < L) (hE : IsStarProjection E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : Commute A B) (hEB : Commute E B) (h : E * A * E ≤ B * E) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    E * shiftRpow L A r * E ≤ shiftRpow L B r * E := by
  sorry

/-- **Inversion.** A bound for `(L + A)^(-r)` between two copies of `E` is a bound for `(L + B)^r E` by `(L + A)^r`,
restricted to any projection `F ≥ E` that commutes with `A`. -/
theorem shiftRpow_mul_proj_le (hL : 0 < L) (hE : IsStarProjection E) (hF : IsStarProjection F) (hEF : E * F = E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hEB : Commute E B) (hFA : Commute F A) {c r : ℝ} (hc : 0 ≤ c)
    (h : E * shiftRpow L A (-r) * E ≤ c • (shiftRpow L B (-r) * E)) :
    shiftRpow L B r * E ≤ c • (shiftRpow L A r * F) := by
  sorry

end Rqc

end
