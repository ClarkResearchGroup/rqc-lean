import Designs.Model.MatchingStatement
import Results.Definitions.CoherentDesigns
import Results.Definitions.ScheduleLaw

/-!
# Strong `k`-designs from random perfect matchings, fixed `k`: the leading term in `n` (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`). `q`, `k`, the error `ε` and `η > 0`
are fixed, `n` is even and large.

* `MatchingStrongAddSharp`: with `u = 2/(q² + 1)`, `(1 + η) (2/log (2 - u) + 1/log (1/u)) log n` independent uniformly random
  perfect matchings, with independent Haar gates on the pairs, form a coherent `k`-design with additive error `ε`. The queries
  may be to `U, Uᵀ, U†, Ū`, adaptively and in superposition. For qubits the coefficient of `log n` is `2/log (8/5) + 1/log
  (5/2) = 5.35`, for every `k ≥ 2`.

`MatchingDesign` (`Results/Strong/Additive/HigherMoments/Matchings.lean`) gives the dependence on `k` and `ε`, with a constant
that is not explicit. Here `n₀` depends on `q`, `k`, `η` and `ε` and is not explicit.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsCoherentDesign scheduleLaw)

/-- **Coherent `k`-designs from random perfect matchings, with the leading term in `n`.** For fixed `q`, `k`, `ε` and every `η
> 0`, `(1 + η) (2/log (2 - 2/(q² + 1)) + 1/log ((q² + 1)/2)) log n` layers suffice for all large even `n`. -/
def MatchingStrongAddSharp : Prop :=
  ∀ (q k : ℕ) (η ε : ℝ), 2 ≤ q → 2 ≤ k → 0 < η → 0 < ε → ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → Even n →
    (1 + η) * ((2 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + 1 / Real.log (((q : ℝ) ^ 2 + 1) / 2)) * Real.log n) ≤ T →
      IsCoherentDesign (scheduleLaw q (matchingSchedule n T)) k ε

end StrongKDesign

end
