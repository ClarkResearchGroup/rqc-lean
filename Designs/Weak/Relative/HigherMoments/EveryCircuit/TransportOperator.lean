import Designs.Weak.Relative.HigherMoments.EveryCircuit.OperatorPowers

/-!
# Transport of a power through a projection: operators

The operator part of Lemma 3 of the proof for every fixed circuit. It is about projections and commuting nonnegative
operators on a finite-dimensional Hilbert space, and does not mention circuits.

In the application `P` is the average over a gate `{x, y}`, `X` the average over the blocks `M`, `D` and `R`, `E` that
over the merged block `M ∪ D` and `R`, `Q` that over `M \ x`, `D \ y`, the gate and `R`. The operators `V`, `W`, `U`
are the Casimir operators of `M ∪ R`, `M ∪ D ∪ R` and `T ∪ R`, where `T` is `M \ x` or the gate.

## Main result

* **`transport_of_bounds`**: from four comparisons with one fixed exponent `σ`, of any sign, the inequality
  `P X (L + V)^(θ σ) P ≤ (1 - r + K θ) (L + W)^(θ σ) E + (r + K θ) (L + U)^(θ σ) Q` for all `θ` in `[0, 1]`.
  For `θ → 0` the constants tend to those of `P X P ≤ (1 - r) E + r Q`.

**Proof.** Let `Y = L + V`, `Z = L + W`, `s = θ σ`, and `X P = E + G` with `G = X P (1 - E)`. Then `E G = 0`,
`G = X (Q - E)`, and `G* G ≤ r (Q - E)`. The left side is `(E + G)* Y^s (E + G)`.

1. *Merged part.* By convexity of `θ ↦ x^θ`: `E Y^s E ≤ (1 + θ C) Z^s E`.
2. *Cross terms.* `E Z^s G = 0`, so `E Y^s G = E (Y^s - Z^s) G`, and `Y^s - Z^s = Z^(s/2) (T - T⁻¹) Y^(s/2)` with
   `T = Y^(s/2) Z^(-s/2)`. By `|sinh (θ a)| ≤ θ sinh |a|` the square of `(T - T⁻¹) E` is at most
   `θ² (Y^σ Z^(-σ) + Y^(-σ) Z^σ)`, so at most `2 C θ²` between two copies of `E`. The cross terms are at most
   `θ √(2 C) (Z^s E + G* Y^s G)`.
3. *Split part.* `sum_conj_rpow_le` for `K₁ = r^(-1/2) G`, `K₂ = E`, `A₁ = Y^σ`, `A₂ = Z^σ`: the operator
   `r⁻¹ G* Y^σ G + Z^σ E` is at most `(5 C³ / r) U^σ Q`, by `hsplit`, `hmerged` and `htarget`. So
   `G* Y^s G ≤ r^(1-θ) (5 C³)^θ (L + U)^s Q - r Z^s E`. The last term lowers the weight of `E` from `1` to `1 - r`.
-/

noncomputable section

namespace Rqc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P X E Q V W U : H →L[ℂ] H} {L : ℝ}

/-- **Transport, operator form.** `C` is a common constant for the four comparisons with the exponent `σ`, the first of
which is needed for both signs. -/
theorem transport_of_bounds (hL : 0 < L) (hP : IsStarProjection P) (hX : IsStarProjection X) (hE : IsStarProjection E)
    (hQ : IsStarProjection Q) (hEX : E * X = E) (hEP : E * P = E) (hEQ : E * Q = E) (hXP : X * P = X * Q)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hU : 0 ≤ U) (cXV : Commute X V) (cQU : Commute Q U) (cWV : Commute W V)
    (cWU : Commute W U) (cWX : Commute W X) (cWP : Commute W P) (cWE : Commute W E) (cWQ : Commute W Q)
    {r C σ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hC : 1 ≤ C)
    -- a gate that joins two blocks merges them with weight at least `1 - r`
    (hgap : ‖X * P * (1 - E)‖ ^ 2 ≤ r)
    -- inside the merged block, the old comparison is like that of the merged block, for both signs
    (hpos : E * shiftRpow L V σ * E ≤ C • (shiftRpow L W σ * E))
    (hneg : E * shiftRpow L V (-σ) * E ≤ C • (shiftRpow L W (-σ) * E))
    -- the same for the new comparison
    (hmerged : E * shiftRpow L U σ * E ≤ C • (shiftRpow L W σ * E))
    -- the merged comparison is bounded by the new one
    (htarget : shiftRpow L W σ * E ≤ C • (shiftRpow L U σ * Q))
    -- without a merge, the old comparison is bounded by the new one
    (hsplit : P * (X * shiftRpow L V σ) * P ≤ C • (shiftRpow L U σ * Q))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    P * (X * shiftRpow L V (θ * σ)) * P ≤
      (1 - r + 40 * C ^ 4 * θ) • (shiftRpow L W (θ * σ) * E) +
        (r + 40 * C ^ 4 * θ) • (shiftRpow L U (θ * σ) * Q) := by
  sorry

end Rqc

end
