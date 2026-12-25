import Designs.Graphs.GridDBrick
import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.MatchingIsoperimetry
import Results.LowerBounds.Geometry

/-!
# Brickwork on a `D`-dimensional grid: the lower bound in depth

`gridDBrickworkDepthLower : GridDBrickworkDepthLower` (`Results/LowerBounds/Geometry.lean`), from `gridDLightcone`
(`MatchingIsoperimetry.lean`) and the brickwork lemmas of `Designs/Graphs/GridDBrick.lean`.
-/

noncomputable section

namespace StrongDesign

open GridDBrick

/-- Brickwork of depth `T < D (L − 1)` gives `τ(S), τ(S^rev) ≥ 1 − q^{−2}`. -/
theorem gridDBrickworkDepthLower : GridDBrickworkDepthLower := by
  intro L D q T M _ σ S hq hS hT
  exact gridDLightcone L D q M T S hq (gridDAdj_of_brickwork hS) (brickwork_layered hS) hT

end StrongDesign
