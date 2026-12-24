import StrongDesign.Brickwork.GridDStatement

/-!
# One-dimensional brickwork at the speed of the walls (statement)

This file imports only Mathlib (through the Statement files of `StrongDesign`). It sharpens the depth of the strong
2-design theorem for one-dimensional brickwork. A wall (a bond where the two sides of the voter set, or of the
partition, differ) is hit by every layer after the first and drifts at speed `v = (q² − 1)/(q² + 1)`, so depth about
`L/v` suffices.

## Main statements

* `TwoDesignBrickworkLineRate`: the two conditions on the depth with a free weight `z ∈ [1, q²]`.
* `TwoDesignBrickworkLineSpeed`: the explicit depth `L/v + O(√(L log(L/ε)) + log(L/ε))`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- `ρ_z = (q²/z + z)/(q² + 1)`: the factor of one layer on a wall potential with weight `z`. -/
def wallRate (q : ℕ) (z : ℝ) : ℝ := ((q : ℝ) ^ 2 / z + z) / ((q : ℝ) ^ 2 + 1)

/-- Drift of a wall per layer, `(q² − 1)/(q² + 1)`. -/
def wallSpeed (q : ℕ) : ℝ := ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1)

/-- One-dimensional brickwork, any `z ∈ [1, q²]`. -/
def TwoDesignBrickworkLineRate : Prop :=
  ∀ (L q T M : ℕ) [NeZero q] (σ : ℕ → Fin 1 × Fin 2) (S : Fin M → Edge (L ^ 1)) (z ε : ℝ),
    2 ≤ L → 2 ≤ q → 1 ≤ T → 1 ≤ z → z ≤ (q : ℝ) ^ 2 → IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 T σ →
    2 * wallRate q z ^ (T - 1) * (∑ j ∈ Finset.range (L - 1), z ^ j) ≤ ε →
    ((L : ℝ) - 1) * (4 * q / ((q : ℝ) + 1) ^ 2) ^ (T - 1) ≤ ε →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 1) q α), advantage S Q₁ Q₂ x ≤ ε

/-- One-dimensional brickwork: depth `L/v + O(√(L log(L/ε)) + log(L/ε))`, `v = (q² − 1)/(q² + 1)`. -/
def TwoDesignBrickworkLineSpeed : Prop :=
  ∀ (L q T M : ℕ) [NeZero q] (σ : ℕ → Fin 1 × Fin 2) (S : Fin M → Edge (L ^ 1)) (ε : ℝ),
    2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 T σ →
    ((L : ℝ) + √(2 * L * log (2 * L / ε) / wallSpeed q) + 2 * log (2 * L / ε) / wallSpeed q) / wallSpeed q + 1 ≤ T →
    log (L / ε) / log (((q : ℝ) + 1) ^ 2 / (4 * q)) + 1 ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 1) q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
