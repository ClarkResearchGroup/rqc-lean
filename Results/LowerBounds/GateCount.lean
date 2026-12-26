import Designs.Model.GraphWeightStatement
import Designs.Model.MatchingStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.RelativeError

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
* `SiteGatesErrorLower`, `SiteGatesErrorLowerFixed`: the dependence on `ε`, order `log (1/ε)` gates at every site.
* `WeakDepthErrorLower`, `GateCountErrorLower`: the dependence on `n` and `ε` together, order `log (n/ε)` layers and
  `n log (n/ε)` gates.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign scheduleLaw circuitLaw randomEdgeLaw)

/-- **Gate count.** A circuit whose schedule, fixed or random, never has more than `L` gates and that is a weak
`k`-design, `k ≥ 2`, with additive error `1/4` has `L ≥ n (log n − 9) / (4 log((q² + 1)/2))`. The bound is positive for
`n > e⁹ ≈ 8100`. -/
def GateCountLower : Prop :=
  ∀ (n q k L : ℕ), 2 ≤ q → 2 ≤ k → ∀ X : RandomSchedule n,
    (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) →
    IsWeakDesign (scheduleLaw q X) k (1 / 4) →
    (n : ℝ) * (Real.log n - 9) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ L

/-- **Depth of random matchings.** If `T` layers, each an independent uniformly random maximum matching of the
complete graph, form a weak `k`-design, `k ≥ 2`, with additive error `1/4`, then
`T ≥ (log n − 9) / (2 log((q² + 1)/2))`. -/
def MatchingDepthLower : Prop :=
  ∀ (n q k T : ℕ), 2 ≤ q → 2 ≤ k →
    IsWeakDesign (scheduleLaw q (matchingSchedule n T)) k (1 / 4) →
    (Real.log n - 9) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2)) ≤ T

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

/-- **Gates at every site: growth with `log (1/ε)`**, for every fixed or random schedule. Let the circuit with random
schedule `X` on `n ≥ 3` sites be a weak `k`-design, `k ≥ 2`, with additive error `ε`, and let `t_v` be the number of
gates at the site `v`. Then `𝔼 (q + 1/q)^(−2 t_v) ≤ 6 ε` for every `v`. Hence the expected number of gates at every site
is at least `log(1/(6ε)) / (2 log(q + 1/q))`, and the expected number of all gates at least `n/2` times this. There is
no lower limit on `ε`. For `n = 2` the statement is false, because one gate is a Haar unitary. -/
def SiteGatesErrorLower : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 3 ≤ n → 2 ≤ k → IsWeakDesign (scheduleLaw q X) k ε →
    (∀ v : Fin n, X.mean (fun S => (((q : ℝ) + 1 / q) ^ (2 * siteGates v S))⁻¹) ≤ 6 * ε) ∧
    (∀ v : Fin n, Real.log (1 / (6 * ε)) ≤
      2 * Real.log ((q : ℝ) + 1 / q) * X.mean fun S => (siteGates v S : ℝ)) ∧
    (n : ℝ) * Real.log (1 / (6 * ε)) ≤ 4 * Real.log ((q : ℝ) + 1 / q) * X.mean fun S => (S.length : ℝ)

/-- **Gates at every site, fixed schedules.** If the circuit with the fixed schedule `S` on `n ≥ 3` sites is a weak
`k`-design, `k ≥ 2`, with additive error `ε`, then every site carries at least `log(1/(6ε)) / (2 log(q + 1/q))` gates.
-/
def SiteGatesErrorLowerFixed : Prop :=
  ∀ (n q k L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 3 ≤ n → 2 ≤ k → IsWeakDesign (circuitLaw q S) k ε →
    ∀ v : Fin n, Real.log (1 / (6 * ε)) / (2 * Real.log ((q : ℝ) + 1 / q)) ≤ siteGates v (List.ofFn S)

/-- **Depth: growth with `n` and `ε`**, order `log (n/ε)` layers for fixed `q`. Let every schedule that `X` takes with
nonzero probability consist of `T` layers of pairwise disjoint gates, for example a fixed schedule of depth `T` or `T`
random matchings, on `n ≥ 3` sites. If the circuit is a weak `k`-design, `k ≥ 2`, with additive error `ε`, then
`T ≥ log(1/(6ε)) / (2 log(q + 1/q))`, and for `ε ≤ 1/4` also `T ≥ (log(n/ε) − 11) / (4 log(q² + 1))`. -/
def WeakDepthErrorLower : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 3 ≤ n → 2 ≤ k →
    (∀ ω, X.prob ω ≠ 0 → IsLayered (X.sched ω).get T) → IsWeakDesign (scheduleLaw q X) k ε →
      Real.log (1 / (6 * ε)) / (2 * Real.log ((q : ℝ) + 1 / q)) ≤ T ∧
      (ε ≤ 1 / 4 → (Real.log (n / ε) - 11) / (4 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ T)

/-- **Gate count: growth with `n` and `ε`**, order `n log (n/ε)` gates for fixed `q`. A circuit on `n ≥ 3` sites whose
schedule, fixed or random, never has more than `L` gates and that is a weak `k`-design, `k ≥ 2`, with additive error
`ε ≤ 1/4` has `L ≥ n (log(n/ε) − 11) / (8 log(q² + 1))`. For constant `ε` the bound `GateCountLower` has the better
constant. -/
def GateCountErrorLower : Prop :=
  ∀ (n q k L : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 3 ≤ n → 2 ≤ k → ε ≤ 1 / 4 →
    (∀ ω, X.prob ω ≠ 0 → (X.sched ω).length ≤ L) → IsWeakDesign (scheduleLaw q X) k ε →
      (n : ℝ) * (Real.log (n / ε) - 11) / (8 * Real.log ((q : ℝ) ^ 2 + 1)) ≤ L

end StrongKDesign

end
