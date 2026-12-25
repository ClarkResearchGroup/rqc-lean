import Designs.ApproxDesign.ScheduleLawStatement
import Designs.ApproxDesign.VariantStatement
import Designs.Model.RandomScheduleStatement
import Designs.Model.WeakStatement
import Designs.Model.MatchingStatement

/-!
# Every random circuit needs order `n log n` gates to be a weak `k`-design

`n` is the number of sites, `q ≥ 2` the local dimension, `k ≥ 2` the order of the design. The circuit draws a list of
two-site gate positions from an arbitrary random schedule `X` (any law, any geometry, a fixed circuit included) and
then independent Haar gates on `U(q²)`; its law is `scheduleLaw q X`. `IsWeakDesign ν k ε` says that `k`
adaptive queries to `U` distinguish `ν` from Haar with probability at most `1/2 + ε/2`; the proof uses only two parallel
queries (`gateCount_of_weakErrLe` in the proof file). This file is part of the audit surface.

## Main definitions

* `GateCountLower`: if every schedule of nonzero probability has at most `L` gates and the circuit is a weak
  `1/4`-approximate `k`-design, then `L ≥ n (log n − 9) / (4 log (q² + 1))`.
* `MatchingDepthLower`: if `T` layers of independent random maximum matchings (`matchingSchedule n T`) form a weak
  `1/4`-approximate `k`-design, then `T ≥ (log n − 9) / (2 log (q² + 1))`.
-/

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign scheduleLaw)

/-- **Gate count.** A random circuit whose schedules all have at most `L` gates and that is a weak
`1/4`-approximate `k`-design has `L ≥ n (log n − 9) / (4 log (q² + 1))`. -/
def GateCountLower : Prop :=
  ∀ (n q k L : ℕ), 2 ≤ q → 2 ≤ k → ∀ X : RandomSchedule n,
    (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) →
    IsWeakDesign (scheduleLaw q X) k (1 / 4) →
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ L

/-- **Depth of random matchings.** `T` layers of independent random maximum matchings that form a weak
`1/4`-approximate `k`-design have `T ≥ (log n − 9) / (2 log (q² + 1))`. -/
def MatchingDepthLower : Prop :=
  ∀ (n q k T : ℕ), 2 ≤ q → 2 ≤ k →
    IsWeakDesign (scheduleLaw q (matchingSchedule n T)) k (1 / 4) →
    (Real.log n - 9) / (2 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T

end StrongKDesign
