import Designs.Model.MatchingStatement
import Results.Strong.Additive.SecondMoments.Matchings

/-!
# Random perfect matchings: the two halves of the sharp bound

`TwoDesignPerfectMatchings` follows from the same bound `2 (n - 1)² ρ^T`, `ρ = matchingRate q`, for the two kinds of
two-query experiments. The advantage is that of the random schedule `matchingSchedule n T`
(`RandomSchedule.advantage`), which `StrongKDesign.sErrLe_randLaw_two_iff` turns into the strong error for `k = 2`.

* `MatchingSameDirection`: both queries in `{U, Uᵀ}`, or both in `{U†, Ū}`. The proof is the theorem
  `matchingSameDirection` in `SameDirection.lean`.
* `MatchingOppositeDirection`: one query from each set. The proof is `matchingOppositeDirection` in
  `OppositeDirection.lean`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign

/-- Two queries in the same direction, against `T ≥ 1` random perfect matching layers on `n ≥ 10` sites. -/
def MatchingSameDirection : Prop :=
  ∀ (n q : ℕ) [NeZero q] (T : ℕ), 2 ≤ q → Even n → 10 ≤ n → 1 ≤ T →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (matchingSchedule n T).advantage Q₁ Q₂ x ≤ 2 * ((n : ℝ) - 1) ^ 2 * matchingRate q ^ T

/-- One forward and one backward query, against `T ≥ 1` random perfect matching layers. -/
def MatchingOppositeDirection : Prop :=
  ∀ (n q : ℕ) [NeZero q] (T : ℕ), 2 ≤ q → Even n → 10 ≤ n → 1 ≤ T →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        (matchingSchedule n T).advantage Q₁ Q₂ x ≤ 2 * ((n : ℝ) - 1) ^ 2 * matchingRate q ^ T

/-- Placeholder until `matchingSameDirection` (`SameDirection.lean`) is there; to be removed then. -/
theorem matchingSameDirection_todo : MatchingSameDirection := by
  sorry

end StrongDesign

end
