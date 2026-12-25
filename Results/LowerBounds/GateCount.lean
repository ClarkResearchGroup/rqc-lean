import Designs.Model.GraphWeightStatement
import Designs.Model.MatchingStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Lower bounds on the number of gates and layers

Bounds that do not use the geometry of the graph. The hypothesis is always a weak design with additive error `ε`. A
strong design with error `ε` is one, and so is a design with relative error `2ε`, so the bounds hold for these as
well.

* `GateCountLower`: order `n log n` gates for fixed `q`, for every distribution of the schedule. `MatchingDepthLower`:
  order `log n` layers of random matchings.
* `WeakDepthNecessary`: order `log n` layers for a fixed schedule, for fixed `q`.
* `OrderDepthLower`, `OrderGraphLower`, `OrderMatchingLower`: the dependence on `k`, for fixed schedules, random edges
  and random matchings.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign scheduleLaw circuitLaw randomEdgeLaw)

/-- **Gate count.** A circuit whose schedule, fixed or random, never has more than `L` gates and that is a weak
`k`-design, `k ≥ 2`, with additive error `1/4` has `L ≥ n (log n − 9) / (4 log (q² + 1))`. The bound is positive for
`n > e⁹ ≈ 8100`. -/
def GateCountLower : Prop :=
  ∀ (n q k L : ℕ), 2 ≤ q → 2 ≤ k → ∀ X : RandomSchedule n,
    (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) →
    IsWeakDesign (scheduleLaw q X) k (1 / 4) →
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ L

/-- **Depth of random matchings.** If `T` layers, each an independent uniformly random maximum matching of the
complete graph, form a weak `k`-design, `k ≥ 2`, with additive error `1/4`, then `T ≥ (log n − 9) / (2 log (q² + 1))`.
-/
def MatchingDepthLower : Prop :=
  ∀ (n q k T : ℕ), 2 ≤ q → 2 ≤ k →
    IsWeakDesign (scheduleLaw q (matchingSchedule n T)) k (1 / 4) →
    (Real.log n - 9) / (2 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T

/-- **Depth needed by a fixed schedule**, order `log n`. If a schedule of depth `t` on `n ≥ 1` sites is a weak
`ε`-approximate `k`-design with `ε < 1`, `k ≥ 2` and `2/(1 − ε) ≤ q^n + 1`, then `log n − log(2 q² (q + 1)² (q − 1)⁻²
log(4/(1 − ε))) ≤ 2 t log(q² + 1)`. A schedule has depth `t` if it is a sequence of `t` layers of pairwise disjoint
gates. For fixed `q` and `ε` the condition `2/(1 − ε) ≤ q^n + 1` holds for all large `n`. -/
def WeakDepthNecessary : Prop :=
  ∀ (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ k → 1 ≤ n → IsLayered S t → ε < 1 →
    2 / (1 - ε) ≤ (q : ℝ) ^ n + 1 → IsWeakDesign (circuitLaw q S) k ε →
      Real.log n - Real.log (2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 * Real.log (4 / (1 - ε))) ≤
        2 * t * Real.log ((q : ℝ) ^ 2 + 1)

/-- **Depth needed by a fixed schedule: growth with `k`**, order `k / log(2k)` for fixed `q`. A schedule of `t` layers
of pairwise disjoint gates that is a weak `ε`-approximate `k`-design, with `1 ≤ k ≤ q^n`, `ε < 1` and
`1 ≤ (1 − ε)⁴ q^{nk}`, has `k log q / ((q⁴ − 1) log(2k)) ≤ t`. The last condition only excludes errors exponentially
close to `1`. -/
def OrderDepthLower : Prop :=
  ∀ (n q L t k : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 1 ≤ k → k ≤ q ^ n → IsLayered S t → ε < 1 →
    1 ≤ (1 - ε) ^ 4 * (q : ℝ) ^ (n * k) → IsWeakDesign (circuitLaw q S) k ε →
      (k : ℝ) * Real.log q / (((q : ℝ) ^ 4 - 1) * Real.log (2 * k)) ≤ t

/-- **Random edges of a graph: growth with `k`**, order `n k / log(k E)` gates for fixed `q` and `ε`, where `E ≥ 1` is
the number of edges. If `T` uniformly random edges form a weak `ε`-approximate `k`-design, `ε < 1`, `k ≤ q^n`, then
`n k log q + 2 log(1 − ε) ≤ T ((q⁴ − 1) log(k + 1) + log(2E))`. -/
def OrderGraphLower : Prop :=
  ∀ (n q T k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 1 ≤ q → k ≤ q ^ n → ε < 1 →
    1 ≤ reE G → IsWeakDesign (randomEdgeLaw q (reW G) T) k ε →
      (n : ℝ) * k * Real.log q + 2 * Real.log (1 - ε)
        ≤ T * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + Real.log (2 * reE G))

/-- **Random matchings: growth with `k`**, order `k / log(k n)` layers for fixed `q` and `ε`. If `T` independent
uniformly random maximum matchings of the complete graph form a weak `ε`-approximate `k`-design, `ε < 1`, `n ≥ 1` and
`k ≤ q^n`, then `2 k log q + 4 log(1 − ε) / n ≤ T ((q⁴ − 1) log(k + 1) + 2 log n)`. -/
def OrderMatchingLower : Prop :=
  ∀ (n q T k : ℕ) (ε : ℝ), 1 ≤ q → 1 ≤ n → k ≤ q ^ n → ε < 1 →
    IsWeakDesign (scheduleLaw q (matchingSchedule n T)) k ε →
    2 * (k : ℝ) * Real.log q + 4 * Real.log (1 - ε) / n
      ≤ T * (((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) + 2 * Real.log n)

end StrongKDesign

end
