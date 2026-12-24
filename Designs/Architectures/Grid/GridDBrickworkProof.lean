import StrongDesign.Brickwork.GridDBrick
import Architectures.Grid.GridDProof

/-!
# Brickwork on a `D`-dimensional grid: the lower bound in depth

`gridDBrickworkDepthLower : GridDBrickworkDepthLower` (`Architectures/Grid/GridDBrickworkStatement.lean`), from
`gridDLightcone` (`Architectures/Grid/GridDProof.lean`) and the brickwork lemmas of
`StrongDesign/Brickwork/GridDBrick.lean`.
-/

noncomputable section

namespace StrongDesign.GridDBrick

variable {L D : ℕ}

end StrongDesign.GridDBrick

namespace StrongDesign

open GridDBrick

/-- Brickwork of depth `T < D (L − 1)` gives `τ(S), τ(S^rev) ≥ 1 − q^{−2}`. -/
theorem gridDBrickworkDepthLower : GridDBrickworkDepthLower := by
  intro L D q T M _ σ S hq hS hT
  exact gridDLightcone L D q M T S hq (gridDAdj_of_brickwork hS) (brickwork_layered hS) hT

end StrongDesign
