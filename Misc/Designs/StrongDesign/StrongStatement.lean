import Designs.Model.TwoQueries.DesignStatement
import Designs.Model.TwoQueries.WeightStatement

/-!
# Strong additive-error 2-designs, all experiments: statements (part not on the main line)

Split off from `Designs/Model/TwoQueries/DesignStatement.lean`, which keeps what the main line uses.

## Main results

* `StrongDesignTheorem` (Theorem 3b route): `R` windows with matching bound `f`,
  `R ≥ 54 Σ_f + 97 log(n²/ε) + 510`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- Strong 2-design, Theorem 3b route: `R ≥ 54 Σ_f + 97 log(n²/ε) + 510` windows with matching bound `f` give
advantage `≤ ε` for every two-query experiment. -/
def StrongDesignTheorem : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (f : ℕ → ℝ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) →
    54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

end StrongDesign
