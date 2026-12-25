import Designs.Graphs.GridDStatement

/-!
# Strong 2-designs on the two-dimensional grid with a smaller constant: statements

This file imports only Mathlib (through the Statement files of `StrongDesign`). It sharpens, for `D = 2`, the
theorems `TwoDesignBrickworkWindows` (`Designs/Strong/Additive/SecondMoments/ArchitecturesStatement.lean`) and
`TwoDesignBrickwork` (`Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean`): the number of windows drops
from
`268 L + 26 log (2n/ε)` to `9 L + 9 log (n/ε)`, where `n = L²`.

## Main statements

* `TwoDesignGrid2Windows`: `R ≥ 9 L + 9 log (L²/ε)` grid windows, with arbitrary gates between them, give advantage
  `≤ ε` for every two-query experiment.
* `TwoDesignGrid2Brickwork`: the same for brickwork, at depth `T ≥ 4 (9 L + 9 log (L²/ε) + 1)`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- `L × L` grid: `R ≥ 9 L + 9 log (L²/ε)` windows that each contain every grid edge, with arbitrary gates between
them, form a strong 2-design with error `ε`. -/
def TwoDesignGrid2Windows : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ 2)) (ε : ℝ), 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L 2) →
    9 * (L : ℝ) + 9 * log ((L : ℝ) ^ 2 / ε) ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 2) q α), advantage S Q₁ Q₂ x ≤ ε

/-- `L × L` brickwork in depth (number of layers `T`). -/
def TwoDesignGrid2Brickwork : Prop :=
  ∀ (L q T M : ℕ) [NeZero q] (σ : ℕ → Fin 2 × Fin 2) (S : Fin M → Edge (L ^ 2)) (ε : ℝ),
    2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder 2 σ → List.ofFn S = brickwork L 2 T σ →
    4 * (9 * (L : ℝ) + 9 * log ((L : ℝ) ^ 2 / ε) + 1) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 2) q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
