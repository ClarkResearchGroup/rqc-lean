import Designs.TwoCopies.MeasurableError.Statement
import Misc.Designs.Architectures.Grid.GridStatement

/-!
# Strong additive-error 2-designs on the two-dimensional grid: statements

This file imports only Mathlib (through Statement files of `StrongDesign` and
`Misc/Designs/Architectures/Grid/GridStatement.lean`); the proofs are in `Misc/Designs/Architectures/Grid/StrongProof.lean`.

## Main statements

* `StrongDesignGrid`: the hypotheses of `GridBrickwork` (`L × L` grid, `R ≥ 756 L + 97 log(L⁴/ε) + 510`) give
  advantage `≤ ε` for every two-query experiment, of any query types (the 2D-grid case of
  `Designs/Model/TwoQueries/DesignStatement.lean`).
* `StrongDesignGridMeas`: the same hypotheses give measurable error `≤ ε` (`MeasErrLe`,
  `Designs/TwoCopies/MeasurableError/Statement.lean`).
-/

open Real

noncomputable section

namespace StrongDesign

/-- Strong 2-design for 2D brickwork: the hypotheses of `GridBrickwork` give advantage `≤ ε` for every two-query
experiment. -/
def StrongDesignGrid : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)) (ε : ℝ), 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridWindow L) →
    756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L * L) q α), advantage S Q₁ Q₂ x ≤ ε

/-- `StrongDesignGrid` in measurable error. -/
def StrongDesignGridMeas : Prop :=
  ∀ (L q M R : ℕ) [NeZero q] (S : Fin M → Edge (L * L)) (ε : ℝ), 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridWindow L) →
    756 * (L : ℝ) + 97 * Real.log ((L : ℝ) ^ 4 / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

end StrongDesign
