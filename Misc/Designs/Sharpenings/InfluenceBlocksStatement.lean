import Designs.Model.TwoQueries.CriteriaStatement

/-!
# Independent blocks with a lower bound on the influences, better constants: statement

`InfluenceBlocksSharp`: `InfluenceBlocks` (`Designs/Model/TwoQueries/CriteriaStatement.lean`) with the rate
`1 - c (q - 1)²/(2 (q + 1)²)` in place of `1 - c/18`, and `1 - c (1 - q⁻²)` for one forward and one backward query.
-/

noncomputable section

namespace StrongDesign

/-- **Block form.** If every pair influence of each of `R` independent blocks is at least `c`, then experiments with
any two queries have small advantage; for a mixed pair the rate is `1 - c (1 - q⁻²)`. -/
def InfluenceBlocksSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (Bs : List (RandomSchedule n)) (R : ℕ) (c : ℝ), 0 ≤ c →
    ∀ a : Matrix (Fin q) (Fin q) ℂ, NotScalar a → R ≤ countBlocks (RandomSchedule.Influences c a) Bs →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          (n : ℝ) ^ 2 * (1 - c * (((q : ℝ) - 1) ^ 2 / (2 * ((q : ℝ) + 1) ^ 2))) ^ R ∧
        (Q₁.forward ≠ Q₂.forward → (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤
          (n : ℝ) ^ 2 * (1 - c * (1 - 1 / (q : ℝ) ^ 2)) ^ R)

end StrongDesign
