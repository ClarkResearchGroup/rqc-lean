import Misc.Designs.BlockEquilibration.WallCost.BurnIn
import Misc.Designs.BlockEquilibration.WallCost.Example
import Misc.Designs.BlockEquilibration.WallCost.Hybrid
import Misc.Designs.BlockEquilibration.WallCost.L2Lower
import Misc.Designs.BlockEquilibration.WallCost.Reverse

/-!
# Wall cost: the remaining statements

The statements of `WallCostStatement.lean` whose proofs need Theorem 2(a) (`mstarReverse`, in `Reverse.lean`) or
Theorem 1 (`wallL2`, in `L2Lower.lean`): the theorem form of Corollary 5.1 (`burnInRatio`), Corollary 5.4
(`brickworkRatio`, `hypercubeRatio`), the bound `δ(S) ≥ θ^{m*(S)}` of Proposition 7 (`wallLowerDelta`) and the hybrid
theorem of Theorem 6 (`hybrid`).
-/

namespace BlockEquilibration

/-- **Corollary 5.1**, theorem form. -/
theorem burnInRatio : BurnInRatio := burnInRatio_of mstarReverse

/-- **Corollary 5.4(a)**: 1D brickwork. -/
theorem brickworkRatio : BrickworkRatio := brickworkRatio_of mstarReverse

/-- **Corollary 5.4(b)**: hypercube. -/
theorem hypercubeRatio : HypercubeRatio := hypercubeRatio_of mstarReverse

/-- **Proposition 7**: `δ(S) ≥ θ^{m*(S)}`. -/
theorem wallLowerDelta : WallLowerDelta := wallLowerDelta_of mstarReverse

/-- **Theorem 6**, hybrid theorem. -/
theorem hybrid : Hybrid := hybrid_of wallL2

end BlockEquilibration
