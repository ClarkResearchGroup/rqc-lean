import Designs.Graphs.GridDStatement

/-!
# One-dimensional brickwork: the sharper depth (statement)

This file imports only Mathlib (through the Statement files of `StrongDesign`). It sharpens the main-line theorem
`StrongDesign.TwoDesignBrickworkLine` (`Designs/Strong/Additive/SecondMoments/ArchitecturesStatement.lean`): the depth
here is `2 (max (3.11 (L − 2) + 4.49 log (L/ε), 17 log (L/ε)) + 1)`, from `StrongDesignUniversalSharp`.

## Main statements

* `TwoDesignBrickworkLineSharp`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- One-dimensional brickwork on `L` sites (`L ^ 1`), `T` layers. -/
def TwoDesignBrickworkLineSharp : Prop :=
  ∀ (L q T M : ℕ) [NeZero q] (σ : ℕ → Fin 1 × Fin 2) (S : Fin M → Edge (L ^ 1)) (ε : ℝ),
    2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 T σ →
    2 * (max (3.11 * ((L : ℝ) - 2) + 4.49 * log (L / ε)) (17 * log (L / ε)) + 1) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 1) q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
