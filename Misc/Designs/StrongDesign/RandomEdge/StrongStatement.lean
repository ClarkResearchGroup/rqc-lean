import Designs.Model.TwoQueries.SameTypeTimeStatement
import Designs.Model.TwoQueries.RandomEdgeStatement

/-!
# Strong 2-designs from gates on independently sampled edges: statement (part not on the main line)

Split off from `Designs/Model/TwoQueries/SameTypeTimeStatement.lean`, which keeps what the main line uses.

## Main results

* `randMixedTime n q ĉ ε = ((3q² + 1)/(q² − 1))² (3 log n + log(1/ε)) / (ĉ n)`, mixed types (one forward query and
  one backward query; Theorem U at `λ = 1`, `theoremUSparsestTau`, with its constants bounded in closed form);
* `StrongDesignRandomEdge`: `T ≥ randMixedTime` and `T ≥ randSameTime` give advantage `≤ ε` for every two-query
  experiment, of any query types.
-/

open Real

noncomputable section

namespace StrongDesign

/-- Mixed-type threshold: `((3q² + 1)/(q² − 1))² (3 log n + log(1/ε)) / (ĉ n)`. -/
def randMixedTime (n q : ℕ) (chat ε : ℝ) : ℝ :=
  ((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 * (3 * Real.log n + Real.log (1 / ε)) / (chat * n)

/-- Strong 2-design from i.i.d. edges: with sparsest-cut constant `ĉ > 0`, `T ≥ randMixedTime` and
`T ≥ randSameTime` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignRandomEdge : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (chat ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, randMixedTime n q chat ε ≤ T → randSameTime n q chat ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign
