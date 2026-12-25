import Misc.Designs.StrongKDesign.ArbGapRouteStatement
import Misc.Designs.StrongKDesign.ArbGapFree
import Misc.Designs.StrongKDesign.Rows.Proof
import Designs.Strong.Additive.HigherMoments.Criteria.RouteConstants
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.ArbStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.MiddleArbRoute
import Misc.Designs.StrongKDesign.MiddleArbRouteStatement
import Misc.Designs.StrongKDesign.NoOS
import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Const
import Misc.Designs.StrongKDesign.Rows.Statement

/-!
# Strong `k`-designs on arbitrary architectures in terms of the path gap, routed middle count

Proofs of the statements of `Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`: those of
`Misc/Designs/StrongKDesign/ArbGapFree.lean` with
the middle theorem supplied by `middleGSweep_pathGapR`
(`Designs/Strong/Additive/HigherMoments/Criteria/RouteConstants.lean`), whose count is `NarbR`.

## Main results

* `arbBlocksKGapR : ArbBlocksKGapR`;
* `arbWindowsKGapR : ArbWindowsKGapR`;
* `pathRowKGapR : PathRowKGapR`;
* `expanderRowKGapR : ExpanderRowKGapR`;
* `pathStairKGapR : PathStairKGapR`;
* `pathBrickKGapR : PathBrickKGapR`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **`ArbBlocksKGapR`** (`Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`): `arbBlocksK` at `κ = 136` with
`middleGSweep_pathGapR`. -/
theorem arbBlocksKGapR : ArbBlocksKGapR := by
  intro n q k g ε B X Y M S hn hq hg hk hε0 hε1 hL hM hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact arbBlocksK n q k g 136 ε (NarbR n q k g (pathGap q k)) (etaArb n q k) B X Y M S hn hq hg hk le_rfl hε0 hε1
    (middleGSweep_pathGapR hgap) hL hM hS

/-- **`ArbWindowsKGapR`** (`Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`): `arbWindowsK` at `κ = 136` with
`middleGSweep_pathGapR`, the minimum evaluated by `kEpsL_136_arb`. -/
theorem arbWindowsKGapR : ArbWindowsKGapR := by
  intro n q k g P R₂ ε R M S hn hq hg hk hε0 hε1 hK2 hP hR2 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  have e := kEpsL_136_arb hq hn hk hε0 hε1
  refine arbWindowsK n q k g P R₂ 136 ε (NarbR n q k g (pathGap q k)) (etaArb n q k) R M S hn hq hg hk le_rfl hε0
    hε1 (middleGSweep_pathGapR hgap) hK2 hP (etaArb_kTheta_pos hn hq hk hε0) (by rwa [e]) hS ?_
  rwa [e]

/-- **`PathRowKGapR`** (`Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`): `pathRowK` at `κ = 136` with
`middleGSweep_pathGapR`, the minimum evaluated by `kEpsL_136_arb`. -/
theorem pathRowKGapR : PathRowKGapR := by
  intro n q k g ε R M S hn hq hg hk hε0 hε1 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine pathRowK n q k g 136 ε (NarbR n q k g (pathGap q k)) (etaArb n q k) R M S hn hq hg hk le_rfl hε0 hε1
    (middleGSweep_pathGapR hgap) (etaArb_kTheta_pos hn hq hk hε0) hS ?_
  rwa [kEpsL_136_arb hq hn hk hε0 hε1]

/-- **`ExpanderRowKGapR`** (`Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`): `expanderRowK` at `κ = 136` with
`middleGSweep_pathGapR`, the minimum evaluated by `kEpsL_136_arb`. -/
theorem expanderRowKGapR : ExpanderRowKGapR := by
  intro n q k g h ε R M S hn hq hg hk h0 h1 hε0 hε1 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine expanderRowK n q k g h 136 ε (NarbR n q k g (pathGap q k)) (etaArb n q k) R M S hn hq hg hk h0 h1 le_rfl
    hε0 hε1 (middleGSweep_pathGapR hgap) (etaArb_kTheta_pos hn hq hk hε0) hS ?_
  rwa [kEpsL_136_arb hq hn hk hε0 hε1]

/-- **`PathStairKGapR`** (`Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`): `pathStairK` at `κ = 136` with
`middleGSweep_pathGapR` (`g = 1`), the minimum evaluated by `kEpsL_136_arb`. -/
theorem pathStairKGapR : PathStairKGapR := by
  intro n q k ε R M S hn hq hk hε0 hε1 hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine pathStairK n q k 136 ε (NarbR n q k 1 (pathGap q k)) (etaArb n q k) R M S hn hq hk le_rfl hε0 hε1
    (middleGSweep_pathGapR hgap) (etaArb_kTheta_pos hn hq hk hε0) hS ?_
  rwa [kEpsL_136_arb hq hn hk hε0 hε1]

/-- **`PathBrickKGapR`** (`Misc/Designs/StrongKDesign/ArbGapRouteStatement.lean`): `pathBrickK` at `κ = 136` with
`middleGSweep_pathGapR` (`g = 2`), the minimum evaluated by `kEpsL_136_arb`. -/
theorem pathBrickKGapR : PathBrickKGapR := by
  intro L q k ε σ s M S hL hq hk hε0 hε1 hσ hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  refine pathBrickK L q k 136 ε (NarbR L q k 2 (pathGap q k)) (etaArb L q k) σ s M S hL hq hk le_rfl hε0 hε1
    (middleGSweep_pathGapR hgap) (etaArb_kTheta_pos hL hq hk hε0) hσ hS ?_
  rwa [kEpsL_136_arb hq hL hk hε0 hε1]

end StrongKDesign

end
