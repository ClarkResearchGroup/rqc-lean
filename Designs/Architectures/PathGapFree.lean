import Architectures.Brickwork.BrickworkFree
import Architectures.Brickwork.WeakLogProof
import Architectures.CompleteGraph.CompleteLogProof
import Architectures.Expander.ExpanderSingleLogFree
import Architectures.PathGapFreeStatement
import StrongKDesign.RandomEdge.WeakCut
import Architectures.RandomEdges.WindowFree
import StrongKDesign.ArbGapPinchFree

/-!
# Strong and weak `k`-designs without a path-gap hypothesis: proofs

Each theorem `xPos` proves the statement `XPos` of `Architectures/PathGapFreeStatement.lean` from the headline theorem
`x`, which assumes `0 < pathGap q k`, and `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`).
-/

namespace StrongKDesign

open StrongDesign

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

theorem randomEdgeMatchedLogPos : RandomEdgeMatchedLogPos := fun q k hq hk =>
  randomEdgeMatchedLog q k hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedDegAnyPos : RandomEdgeMatchedDegAnyPos := fun q k D hq hk =>
  randomEdgeMatchedDegAny q k D hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedLogConstPos : RandomEdgeMatchedLogConstPos := fun q k hq hk =>
  randomEdgeMatchedLogConst q k hq hk (pathGap_pos hq (by omega))

theorem randomEdgeMatchedDegAnyConstPos : RandomEdgeMatchedDegAnyConstPos := fun q k D hq hk =>
  randomEdgeMatchedDegAnyConst q k D hq hk (pathGap_pos hq (by omega))

theorem windowMatchedExPos : WindowMatchedExPos := fun q k hq hk =>
  windowMatchedEx q k hq hk (pathGap_pos hq (by omega))

theorem windowMatchedSparseExPos : WindowMatchedSparseExPos := fun q k hq hk =>
  windowMatchedSparseEx q k hq hk (pathGap_pos hq (by omega))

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
