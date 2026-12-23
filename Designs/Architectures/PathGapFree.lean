import Architectures.PathGapFreeStatement
import Architectures.AllToAll.Annealed.Assembly
import Architectures.AllToAll.Witness.Assembly
import Architectures.Brickwork.BrickworkFree
import Architectures.Brickwork.WeakLogProof
import Architectures.CompleteGraph.CompleteLogProof
import Architectures.Expander.ExpanderLogProof
import Architectures.Expander.ExpanderSingleLogFree
import Architectures.RandomEdges.MatchedConstArith
import Architectures.RandomEdges.MatchedExpander
import Architectures.RandomEdges.MatchedFree
import Architectures.RandomEdges.MatchedLogFree
import Architectures.RandomEdges.RandomEdge.Headline
import Architectures.RandomEdges.RandomEdgeCutFree
import Architectures.RandomEdges.RandomEdgeExpanderFree
import Architectures.RandomEdges.RandomEdgeGraphFree
import Architectures.RandomEdges.RandomEdgeSingleFree
import Architectures.RandomEdges.WindowFree
import Architectures.Star.StarFree
import StrongKDesign.ArbGapPinchFree
import StrongKDesign.WeakLogRouteProof
import StrongKDesign.Middle.PathGapPos

/-!
# Strong and weak `k`-designs without a path-gap hypothesis: proofs

Each theorem `xPos` proves the statement `XPos` of `Architectures/PathGapFreeStatement.lean` from the headline theorem
`x`, which assumes `0 < pathGap q k`, and `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`).
-/

namespace StrongKDesign

open StrongDesign

theorem allToAllKDesignAnnealedPos : AllToAllKDesignAnnealedPos := fun n q k T ε h1 hq hk h4 h5 =>
  allToAllKDesignAnnealed n q k T ε h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem allToAllKDesignWitnessPos : AllToAllKDesignWitnessPos := fun n q k T ε h1 hq hk h4 h5 =>
  allToAllKDesignWitness n q k T ε h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem brickworkKDepthGapPos : BrickworkKDepthGapPos := fun L D q k T M σ S ε h1 h2 hq hk h5 h6 =>
  brickworkKDepthGap L D q k T M σ S ε h1 h2 hq hk h5 h6 (pathGap_pos hq (by omega))

theorem brickworkKSweepsGapPos : BrickworkKSweepsGapPos := fun L D q k s M σ S ε h1 h2 hq hk h5 h6 =>
  brickworkKSweepsGap L D q k s M σ S ε h1 h2 hq hk h5 h6 (pathGap_pos hq (by omega))

theorem weakBrickworkSweepsLogGapPos : WeakBrickworkSweepsLogGapPos := fun L D q k s M σ S ε h1 h2 hq hk h5 h6 =>
  weakBrickworkSweepsLogGap L D q k s M σ S ε h1 h2 hq hk h5 h6 (pathGap_pos hq hk)

theorem completeKDesignLogGapPos : CompleteKDesignLogGapPos := fun n q k ε h1 hq hk h4 h5 =>
  completeKDesignLogGap n q k ε h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem expanderKDesignLogGapPos : ExpanderKDesignLogGapPos := fun hWin n q k D h ε G _ h1 hq hk h4 h5 h6 h7 =>
  expanderKDesignLogGap hWin n q k D h ε G h1 hq hk h4 h5 h6 h7 (pathGap_pos hq (by omega))

theorem middleGraphGapSPos : MiddleGraphGapSPos := fun n q k g d h θ G _ hq h2 hk h4 h5 h6 h7 =>
  middleGraphGapS n q k g d h θ G hq h2 hk h4 h5 h6 h7 (pathGap_pos hq (by omega))

theorem expanderGraphKGapSPos : ExpanderGraphKGapSPos := fun n q k g d h ε G _ R M S hq h2 hk h4 h5 h6 h7 =>
  expanderGraphKGapS n q k g d h ε G R M S hq h2 hk h4 h5 h6 h7 (pathGap_pos hq (by omega))

theorem expanderGraphKGapAllPos : ExpanderGraphKGapAllPos := fun n q k g d h ε G _ R M S h1 hq h3 hk h5 h6 h7 h8 =>
  expanderGraphKGapAll n q k g d h ε G R M S h1 hq h3 hk h5 h6 h7 h8 (pathGap_pos hq (by omega))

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

theorem randomEdgeMatchedLogPos : RandomEdgeMatchedLogPos := fun q k hq hk =>
  randomEdgeMatchedLog q k hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedDegAnyPos : RandomEdgeMatchedDegAnyPos := fun q k D hq hk =>
  randomEdgeMatchedDegAny q k D hq hk (pathGap_pos hq (by omega))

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

theorem windowMatchedExPos : WindowMatchedExPos := fun q k hq hk =>
  windowMatchedEx q k hq hk (pathGap_pos hq (by omega))

theorem windowMatchedSparseExPos : WindowMatchedSparseExPos := fun q k hq hk =>
  windowMatchedSparseEx q k hq hk (pathGap_pos hq (by omega))

theorem starKDesignWitnessPos : StarKDesignWitnessPos := fun n q k T ε c h1 hq hk h4 h5 =>
  starKDesignWitness n q k T ε c h1 hq hk h4 h5 (pathGap_pos hq (by omega))

theorem middleGSweepGapPPos : MiddleGSweepGapPPos := fun n q k g hq hk =>
  middleGSweepGapP n q k g (pathGap_pos hq hk)

theorem arbBlocksKGapPPos : ArbBlocksKGapPPos := fun n q k g ε B X Y M S h1 hq h3 hk h5 h6 =>
  arbBlocksKGapP n q k g ε B X Y M S h1 hq h3 hk h5 h6 (pathGap_pos hq (by omega))

theorem arbWindowsKGapPPos : ArbWindowsKGapPPos := fun n q k g P R₂ ε R M S h1 hq h3 hk h5 h6 =>
  arbWindowsKGapP n q k g P R₂ ε R M S h1 hq h3 hk h5 h6 (pathGap_pos hq (by omega))

theorem weakRandomEdgeCutGapPos : WeakRandomEdgeCutGapPos := fun n q k w c T ε h1 hq hk h4 h5 h6 =>
  weakRandomEdgeCutGap n q k w c T ε h1 hq hk h4 h5 h6 (pathGap_pos hq hk)

theorem weakGSweepLogGapRPos : WeakGSweepLogGapRPos := fun n q k g M S ε h1 hq hk h4 h5 =>
  weakGSweepLogGapR n q k g M S ε h1 hq hk h4 h5 (pathGap_pos hq hk)

/-- `windowTwoPart` without the hypothesis `0 < pathGap q k`. -/
theorem windowTwoPartPos : ∀ q k : ℕ, 2 ≤ q → 2 ≤ k → WinTwoPart q k := fun q k hq hk =>
  windowTwoPart q k hq hk (pathGap_pos hq (by omega))

end StrongKDesign
