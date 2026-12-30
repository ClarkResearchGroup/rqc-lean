import Designs.Model.MatchingStatement
import Results.Definitions.AdditiveError
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Weak `k`-designs from random perfect matchings, fixed `k`: the leading term in `n` (statements)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`). `q`, `k` and a number
`r > 2/(q² + 1)` are fixed, `n` is even and large. The number of layers has the leading term of the case `k = 2`; `k`
enters only through an additive constant `C = C(q, k, r)` that does not depend on `n` and `ε`. The constants `C` and `n₀`
are not explicit.

* `RelMatchingSharp`: relative error `ε`, `log (n/ε) / log (1/r) + C` layers. For `r → 2/(q² + 1)` and qubits the
  coefficient of `log n` tends to `1/log (5/2) = 1.09`. By `RelativeDepthLowerMatchings`
  (`Results/LowerBounds/WeakRelativeError.lean`) it cannot be smaller than that for any `k ≥ 2`.
* `AddMatchingSharp`: additive error `ε` for `k` parallel queries to `U`, `(log (n)/2 + log (1/ε)) / log (1/r) + C` layers.
  The coefficient of `log n` tends to `0.55` for qubits. By `WeakAdditiveLayersLower`
  (`Misc/Designs/SummaryTables/Constants.lean`, also for parallel queries) it cannot be smaller for any `k ≥ 2`.

`RelMatchingLinear` (`Results/Weak/Relative/HigherMoments.lean`) has a constant that does not depend on `k`, but a larger
coefficient of `log n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign DiamondLe scheduleLaw)

/-- **Relative error.** For `r > 2/(q² + 1)` there are `C` and `n₀`, depending on `q`, `k` and `r`, such that for every even
`n ≥ n₀` and `0 < ε ≤ 1`, `T ≥ log (n/ε) / log (1/r) + C` independent uniformly random perfect matchings, with
independent Haar gates on the pairs, form a weak `k`-design with relative error `ε`. -/
def RelMatchingSharp : Prop :=
  ∀ (q k : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 → ∃ (C : ℝ) (n₀ : ℕ),
    ∀ (n T : ℕ) (ε : ℝ), n₀ ≤ n → Even n → 0 < ε → ε ≤ 1 → Real.log (n / ε) / Real.log (1 / r) + C ≤ T →
      IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Additive error, parallel queries.** For `r > 2/(q² + 1)` there are `C` and `n₀`, depending on `q`, `k` and `r`, such
that for every even `n ≥ n₀` and `0 < ε ≤ 1`, after `T ≥ (log (n)/2 + log (1/ε)) / log (1/r) + C` independent uniformly
random perfect matchings the `k`-copy channel is within `ε` of the Haar one in diamond norm. -/
def AddMatchingSharp : Prop :=
  ∀ (q k : ℕ) (r : ℝ), 2 ≤ q → 2 / ((q : ℝ) ^ 2 + 1) < r → r < 1 → ∃ (C : ℝ) (n₀ : ℕ),
    ∀ (n T : ℕ) (ε : ℝ), n₀ ≤ n → Even n → 0 < ε → ε ≤ 1 →
      (Real.log n / 2 + Real.log (1 / ε)) / Real.log (1 / r) + C ≤ T →
        DiamondLe (scheduleLaw q (matchingSchedule n T)) (fun _ : Fin k => .fwd) ε

end StrongKDesign

end
