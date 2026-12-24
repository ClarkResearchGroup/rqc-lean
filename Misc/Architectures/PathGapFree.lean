import Architectures.PathGapFree
import Misc.Architectures.Brickwork.WeakLogProof
import Misc.Architectures.PathGapFreeStatement
import Misc.Architectures.RandomEdges.MatchedExpander
import Misc.Architectures.RandomEdges.RandomEdgeExpanderFree
import Misc.Architectures.Star.StarFree
import Misc.StrongKDesign.RandomEdge.WeakCut
import Misc.StrongKDesign.WeakLogRouteProof

/-!
# Strong and weak `k`-designs without a path-gap hypothesis: proofs

This file holds the part of `Architectures/PathGapFree.lean` that only superseded results use.

Each theorem `xPos` proves the statement `XPos` of `Architectures/PathGapFreeStatement.lean` from the headline theorem
`x`, which assumes `0 < pathGap q k`, and `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`).
-/

namespace StrongKDesign

open StrongDesign

theorem allToAllKDesignAnnealedPos : AllToAllKDesignAnnealedPos := fun n q k T ε h1 hq hk h4 h5 =>
  allToAllKDesignAnnealed n q k T ε h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem allToAllKDesignWitnessPos : AllToAllKDesignWitnessPos := fun n q k T ε h1 hq hk h4 h5 =>
  allToAllKDesignWitness n q k T ε h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeExpanderKGapAllPos : RandomEdgeExpanderKGapAllPos := fun n q k d h ε G _ T h1 hq hk h4 h5 h6 h7 =>
  randomEdgeExpanderKGapAll n q k d h ε G T h1 hq hk h4 h5 h6 h7 (pathGap_pos hq (by omega))

theorem randomEdgeMatchedDegPos : RandomEdgeMatchedDegPos := fun n q k θ G _ T₂ T h1 hq hk =>
  randomEdgeMatchedDeg n q k θ G T₂ T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeUpperDegPos : RandomEdgeUpperDegPos := fun n q k θ G _ T h1 hq hk =>
  randomEdgeUpperDeg n q k θ G T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedExpanderPos : RandomEdgeMatchedExpanderPos := fun n q k d h A θ G _ T₂ T h1 hq hk =>
  randomEdgeMatchedExpander n q k d h A θ G T₂ T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedExpanderConstPos : RandomEdgeMatchedExpanderConstPos := fun n q k d h A G _ T₂ T h1 hq hk =>
  randomEdgeMatchedExpanderConst n q k d h A G T₂ T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedExpanderSamePos : RandomEdgeMatchedExpanderSamePos := fun n q k d h A θ G _ T₂ T h1 hq hk =>
  randomEdgeMatchedExpanderSame n q k d h A θ G T₂ T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedCompletePos : RandomEdgeMatchedCompletePos := fun n q k θ T₂ T h1 hq hk =>
  randomEdgeMatchedComplete n q k θ T₂ T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedCompleteConstPos : RandomEdgeMatchedCompleteConstPos := fun n q k T₂ T h1 hq hk =>
  randomEdgeMatchedCompleteConst n q k T₂ T h1 hq hk (pathGap_pos hq (by omega))

theorem randomEdgeStrongMatchedPos : RandomEdgeStrongMatchedPos := fun n q k c θ G _ T₂ T h1 hq hk h4 h5 =>
  randomEdgeStrongMatched n q k c θ G T₂ T h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeStrongMatchedRangePos : RandomEdgeStrongMatchedRangePos := fun n q k c θ G _ T₂ T h1 hq hk h4 h5 =>
  randomEdgeStrongMatchedRange n q k c θ G T₂ T h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeStrongMatchedPolyPos : RandomEdgeStrongMatchedPolyPos := fun n q k c θ G _ T₂ T h1 hq hk h4 h5 h6 =>
  randomEdgeStrongMatchedPoly n q k c θ G T₂ T h1 hq hk h4 h5 h6 (pathGap_pos hq (by omega))

theorem randomEdgeCutMiddlePos : RandomEdgeCutMiddlePos := fun n q k c θ G _ a b h1 hq hk h4 h5 =>
  randomEdgeCutMiddle n q k c θ G a b h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeCutMiddleAllPos : RandomEdgeCutMiddleAllPos := fun n q k c θ G _ a b h1 hq hk h4 h5 =>
  randomEdgeCutMiddleAll n q k c θ G a b h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeGraphKLiftCutPos : RandomEdgeGraphKLiftCutPos := fun n q k c ε G _ T₂ T h1 hq hk h4 h5 =>
  randomEdgeGraphKLiftCut n q k c ε G T₂ T h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeGraphKLiftPos : RandomEdgeGraphKLiftPos := fun n q k ε G _ T₂ T h1 hq hk h4 h5 =>
  randomEdgeGraphKLift n q k ε G T₂ T h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeGraphKGapCutPos : RandomEdgeGraphKGapCutPos := fun n q k chat ε G _ T h1 hq hk h4 h5 h6 =>
  randomEdgeGraphKGapCut n q k chat ε G T h1 hq hk h4 h5 h6 (pathGap_pos hq (by omega))

theorem randomEdgeGraphKGapDegPos : RandomEdgeGraphKGapDegPos := fun n q k d lam ε G _ T h1 hq hk h4 h5 h6 h7 h8 =>
  randomEdgeGraphKGapDeg n q k d lam ε G T h1 hq hk h4 h5 h6 h7 h8 (pathGap_pos hq (by omega))

theorem randomEdgeSingleMiddlePos : RandomEdgeSingleMiddlePos := fun n q k θ G _ a b h1 hq hk h4 h5 =>
  randomEdgeSingleMiddle n q k θ G a b h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeSingleMiddleAllPos : RandomEdgeSingleMiddleAllPos := fun n q k θ G _ a b h1 hq hk h4 h5 =>
  randomEdgeSingleMiddleAll n q k θ G a b h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem randomEdgeGraphKLiftSinglePos : RandomEdgeGraphKLiftSinglePos := fun n q k ε G _ T₂ T h1 hq hk h4 h5 =>
  randomEdgeGraphKLiftSingle n q k ε G T₂ T h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem starKDesignWitnessPos : StarKDesignWitnessPos := fun n q k T ε c h1 hq hk h4 h5 =>
  starKDesignWitness n q k T ε c h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem weakBrickworkSweepsLogGapPos : WeakBrickworkSweepsLogGapPos := fun L D q k s M σ S ε h1 h2 hq hk h5 h6 =>
  weakBrickworkSweepsLogGap L D q k s M σ S ε h1 h2 hq hk h5 h6 (pathGap_pos hq hk)

theorem weakRandomEdgeCutGapPos : WeakRandomEdgeCutGapPos := fun n q k w c T ε h1 hq hk h4 h5 h6 =>
  weakRandomEdgeCutGap n q k w c T ε h1 hq hk h4 h5 h6 (pathGap_pos hq hk)

theorem weakGSweepLogGapRPos : WeakGSweepLogGapRPos := fun n q k g M S ε h1 hq hk h4 h5 =>
  weakGSweepLogGapR n q k g M S ε h1 hq hk h4 h5 (pathGap_pos hq hk)

end StrongKDesign
