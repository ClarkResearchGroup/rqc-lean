import Designs.Model.WeakStatement
import Results.LowerBounds.ChainDepth

/-!
# Weak designs with additive error on the open chain need depth `log n / (2 log ((q² + 1)/(2q)))`

The circuits have `T` layers of disjoint gates, and every gate acts on two neighbouring sites of the open chain of `n`
sites (`OnChain`). The bounds hold for every additive error `ε < 1` and every `k ≥ 2`, and already for experiments
that make their queries to `U` in parallel (`WeakErrLe`). For qubits they are `2.24 log n − 2.24 log (112/(1 − ε))`
layers.

* `ChainWeakDepthLower`: every such circuit, with a fixed or random schedule; bonds may be left out.
* `BrickworkWeakDepthLower`: one-dimensional brickwork, with either type of first layer. The coefficient of `log n` is
  the one of the upper bound `BrickworkWeakParallel` (`Misc/Designs/Sharpenings/Merge/ParallelStatement.lean`), so it is
  sharp for every `q` and every `k ≥ 2`.
* `BrickworkWeakDesignLower`: the same for `IsWeakDesign`, which also allows adaptive experiments.

The dependence on `ε` is not sharp; `WeakDepthErrorLower` (`Results/LowerBounds/GateCount.lean`) has a term `log (1/ε)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign circuitLaw)

/-- **Depth of weak designs on the open chain, additive error.** If a circuit of `T` layers of disjoint
nearest-neighbour gates, with a fixed or random schedule, is within `ε < 1` of Haar measure for `k ≥ 2` parallel
queries, then `T ≥ (log n − log (112/(1 − ε))) / (2 log ((q² + 1)/(2q)))`. -/
def ChainWeakDepthLower : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε < 1 →
    (∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) →
    WeakErrLe (randLaw q X) k ε →
      (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

/-- **Depth of one-dimensional brickwork, weak additive error.** `ChainWeakDepthLower` for `T` layers of brickwork, with
either type of first layer. -/
def BrickworkWeakDepthLower : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε < 1 →
    WeakErrLe (lawAvg (q := q) (chainBrickwork n s T).get) k ε →
      (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

/-- **One-dimensional brickwork as a weak `k`-design.** `BrickworkWeakDepthLower` for adaptive experiments. -/
def BrickworkWeakDesignLower : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε < 1 →
    IsWeakDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
      (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

end StrongKDesign

end
