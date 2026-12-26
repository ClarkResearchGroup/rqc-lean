import Designs.Model.TwoQueries.LightConeStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.LowerBounds.ChainDepth
import Results.Strong.Relative

/-!
# Weak designs with additive error on the open chain need depth `log n / (2 log ((q² + 1)/(2q)))`

The circuits have `T` layers of disjoint gates, and every gate acts on two neighbouring sites of the open chain of `n`
sites (`OnChain`). The bounds hold for every additive error `ε < 1` and every `k ≥ 2`. For qubits they are
`2.24 log n − 2.24 log (112/(1 − ε))` layers.

* `ChainWeakDepthLower`: every such circuit, with a fixed or random schedule; bonds may be left out.
* `BrickworkWeakDepthLower`: one-dimensional brickwork, with either type of first layer.

The proofs use only experiments that make their queries to `U` in parallel; the versions with that hypothesis
(`WeakErrLe`) are `chainWeakDepth_of_weakErrLe` and `brickworkWeakDepth_of_weakErrLe` in
`Designs/LowerBounds/WeakAdditiveBrickwork/Proof.lean`. For parallel queries, fixed `k`, `q` and `ε`, brickwork reaches
this depth to leading order in `n` (`BrickworkWeakParallel` in `Misc/Designs/Sharpenings/Merge/ParallelStatement.lean`),
so the coefficient of `log n` is sharp there. The dependence on `ε` is not sharp; `WeakDepthErrorLower`
(`Results/LowerBounds/GateCount.lean`) has a term `log (1/ε)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsWeakDesign scheduleLaw circuitLaw)

/-- **Depth of weak designs on the open chain, additive error.** If a circuit of `T` layers of disjoint
nearest-neighbour gates, with a fixed or random schedule, is a weak `k`-design with additive error `ε < 1`, `k ≥ 2`,
then `T ≥ (log n − log (112/(1 − ε))) / (2 log ((q² + 1)/(2q)))`. -/
def ChainWeakDepthLower : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε < 1 →
    (∀ ω, IsLayered (X.sched ω).get T ∧ OnChain (X.sched ω)) →
    IsWeakDesign (scheduleLaw q X) k ε →
      (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

/-- **Depth of one-dimensional brickwork, weak additive error.** `ChainWeakDepthLower` for `T` layers of brickwork, with
either type of first layer. -/
def BrickworkWeakDepthLower : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → ε < 1 →
    IsWeakDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
      (Real.log n - Real.log (112 / (1 - ε))) / (2 * Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T

end StrongKDesign

end
