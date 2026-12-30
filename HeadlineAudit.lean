import Designs
import EntropyRates
import ExactEntropy
import Noisy
import PathGap
import Results

/-!
# Headline audit

The headline theorems of the main-line projects with their axioms. For unitary designs these are the proofs of all
statements in `Results/`, in the order of its files; a statement that is added to or removed from `Results/` is added
or removed here as well. `theorem4` is proved in `EntropyRates`, hence the import. Every `#print axioms` line must
read `[propext, Classical.choice, Quot.sound]`. `Results/` and the Statement files of the other projects fix the
statements (they are the audit surface); the `example` lines check that the proofs of the design theorems prove the
Props of `Results/`. Headline theorems in `Misc/` are audited in `MiscAudit.lean`.

This file is a non-default target (`lake build HeadlineAudit`).  To compare against the recorded output, run
`lake env lean HeadlineAudit.lean > /tmp/headline.txt` after a build and
`diff HeadlineAudit.expected /tmp/headline.txt`; the diff must be empty (the output must match
`HeadlineAudit.expected`).
-/

/-! ### Monitored circuits and the spectral gap in one dimension -/

#print axioms ExactEntropyStatement.theorem4
#print axioms ExactEntropyStatement.theoremVar3_final
#print axioms ExactEntropyStatement.theoremConc3
#print axioms ExactEntropyStatement.theoremMeanAllTau
#print axioms ExactEntropyStatement.theorem1Lim
#print axioms NoisyStatement.theoremP
#print axioms NoisyStatement.theoremPineq
#print axioms NoisyStatement.theoremN1
#print axioms NoisyStatement.theoremN1explicit
#print axioms NoisyStatement.theoremN1start
#print axioms NoisyStatement.theoremN1startExplicit
#print axioms NoisyStatement.theoremN2
#print axioms NoisyStatement.corollaryN
#print axioms NoisyStatement.chainNonzero
#print axioms NoisyStatement.theoremN2'
#print axioms NoisyStatement.corollaryN'
#print axioms NoisyStatement.bornTransferProb
#print axioms NoisyStatement.bornTransferTV
#print axioms NoisyStatement.bornTransferExplicit
#print axioms NoisyStatement.bornTransferCrude
#print axioms NoisyA.theoremA_b
#print axioms NoisyA.theoremA_a
#print axioms NoisyA.theoremA_entropy_b
#print axioms NoisyA.theoremA_entropy_a
#print axioms NoisyA.muExists
#print axioms NoisyA.hierExists
#print axioms PathGap.gapTheorem
#print axioms PathGap.pathGapTheorem
#print axioms PathGap.brickworkTheorem
#print axioms PathGap.Qubit.qubitGapTheorem
#print axioms PathGap.Qubit.qubitPathGapTheorem
#print axioms PathGap.Qubit.qubitBrickworkTheorem
#print axioms StrongKDesign.pathGapGe_value

/-! ### `Results/SpectralGap.lean` -/

#print axioms StrongKDesign.windowGap
#print axioms StrongKDesign.windowProductGap
#print axioms StrongKDesign.randomGateGap
#print axioms StrongKDesign.randomGateGapUpper
#print axioms StrongKDesign.twoCopyWindowGap
#print axioms StrongKDesign.twoCopyWindowProductGap
#print axioms StrongKDesign.brickworkTwoCopyNorm
#print axioms StrongKDesign.brickworkExtremalTwoCopies

/-! ### `Results/Strong/Additive/SecondMoments/Criteria.lean` -/

#print axioms StrongDesign.influenceUpper
#print axioms StrongDesign.influenceLower
#print axioms StrongDesign.connectivityTheorem
#print axioms StrongDesign.blockCriterion
#print axioms StrongDesign.influenceTime
#print axioms StrongDesign.strongDesignUniversal

/-! ### `Results/Strong/Additive/SecondMoments/Sweeps/AnyGraph.lean` -/

#print axioms StrongKDesign.diameterDesign
#print axioms StrongKDesign.repeatedSweepDesign
#print axioms StrongKDesign.profileK2
#print axioms StrongKDesign.twoDesignChosen

/-! ### `Results/Strong/Additive/SecondMoments/Sweeps/Architectures.lean` -/

#print axioms StrongDesign.twoDesignBrickwork

/-! ### `Results/Strong/Additive/SecondMoments/RandomEdges/AnyGraph.lean` -/

#print axioms StrongDesign.twoDesignRandomEdges
#print axioms StrongDesign.twoDesignDiam

/-! ### `Results/Strong/Additive/SecondMoments/RandomEdges/Architectures.lean` -/

#print axioms StrongDesign.twoDesignAllToAll
#print axioms StrongDesign.twoDesignHypercube
#print axioms StrongDesign.twoDesignStar
#print axioms StrongDesign.twoDesignPath
#print axioms StrongDesign.twoDesignGridRandom

/-! ### `Results/Strong/Additive/SecondMoments/Matchings.lean` -/

#print axioms StrongDesign.twoDesignMatchings
#print axioms StrongDesign.twoDesignPerfectMatchings

/-! ### `Results/Strong/Additive/SecondMoments/Trees.lean` -/

#print axioms StrongDesign.strongDesignTreeModerate
#print axioms StrongDesign.strongDesignTree
#print axioms StrongDesign.treeDesignLower
#print axioms StrongDesign.TreeSlow.treeSlowDesign

/-! ### `Results/Strong/Additive/HigherMoments/Criteria.lean` -/

#print axioms StrongKDesign.cascadeLift
#print axioms StrongKDesign.quadraticLift
#print axioms StrongKDesign.windowsKDesign

/-! ### `Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean` -/

#print axioms StrongKDesign.sweepSharpDesign
#print axioms StrongKDesign.periodicDesign
#print axioms StrongKDesign.rowDiam
#print axioms StrongKDesign.periodicProfileDesign
#print axioms StrongKDesign.Chosen.chosenDesign

/-! ### `Results/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` -/

#print axioms StrongKDesign.rowGrid
#print axioms StrongKDesign.rowPathCycle
#print axioms StrongKDesign.rowTree
#print axioms StrongKDesign.rowDaryTree
#print axioms StrongKDesign.rowExpander

/-! ### `Results/Strong/Additive/HigherMoments/RandomEdges/AnyGraph.lean` -/

#print axioms StrongKDesign.randomEdgeMatchedLogLog
#print axioms StrongKDesign.randomEdgeSharpLogLog
#print axioms StrongKDesign.randomEdgeSharpDesign
#print axioms StrongKDesign.randomEdgeMatchedLogPoly
#print axioms StrongKDesign.randomEdgeMatchedDegAnyPoly
#print axioms StrongKDesign.randomEdgeMatchedErrDivNConst
#print axioms StrongKDesign.randomEdgeExpansionConstCasc
#print axioms StrongKDesign.randomEdgeExpansionDegConstCasc
#print axioms StrongKDesign.randomEdgeDiamConstCasc

/-! ### `Results/Strong/Additive/HigherMoments/RandomEdges/Architectures.lean` -/

#print axioms StrongKDesign.randomEdgeAllToAllConstCasc
#print axioms StrongKDesign.randomEdgeStarConstCasc

/-! ### `Results/Strong/Additive/HigherMoments/Matchings.lean` -/

#print axioms StrongKDesign.matchingDesign

/-! ### `Results/Strong/Relative.lean` -/

#print axioms StrongKDesign.matchingRelDesign
#print axioms StrongKDesign.randomPairsRelDesign
#print axioms StrongKDesign.brickworkRelDesign
#print axioms StrongKDesign.strongRelBrickworkOrder
#print axioms StrongKDesign.strongRelMatchingOrder
#print axioms StrongKDesign.strongRelGridOrder
#print axioms StrongKDesign.weakToStrongRelative
#print axioms StrongKDesign.strongRelKDesign
#print axioms StrongKDesign.strongRelRandomEdge
#print axioms StrongKDesign.gridBrickworkRelDesign
#print axioms StrongKDesign.strongRelRandomEdgeGraph
#print axioms StrongKDesign.strongRelRandomPairs
#print axioms StrongKDesign.matchingRelOrder
#print axioms StrongKDesign.brickworkRelOrder

/-! ### `Results/Weak/Additive.lean` -/

#print axioms ApproxDesign.relativeImpliesWeak
#print axioms ApproxDesign.coherentDoubling
#print axioms ApproxDesign.coherentIffStrongTwo
#print axioms ApproxDesign.coherentSeparation

/-! ### `Results/Definitions/AdditiveEquivalence.lean` -/

#print axioms ApproxDesign.additiveOfStrong
#print axioms ApproxDesign.strongIffAdditive
#print axioms ApproxDesign.strongIffAdditiveCircuit

/-! ### `Results/Weak/AdditiveFromRelative.lean` -/

#print axioms ApproxDesign.additiveOfRelativeRoundTrip
#print axioms ApproxDesign.additiveOfRelativeCircuit
#print axioms ApproxDesign.additiveOfRelativeDepth

/-! ### `Results/Weak/Relative/SecondMoments.lean` -/

#print axioms StrongDesign.relativeCriterion
#print axioms StrongDesign.relativeConverse
#print axioms StrongDesign.relativeDesignFixedSchedule
#print axioms StrongDesign.relativeDesignEdges
#print axioms StrongDesign.relativeDesignTree
#print axioms StrongDesign.relativeDesignBrickwork1D

/-! ### `Results/Weak/Relative/Anticoncentration.lean` -/

#print axioms BlockEquilibration.Collision.meanCollisionHaar
#print axioms BlockEquilibration.Collision.collisionOfRelativeDesign
#print axioms BlockEquilibration.Collision.anticoncentrationRelative
#print axioms BlockEquilibration.Collision.anticoncentrationRelativeLayers
#print axioms BlockEquilibration.Collision.anticoncentrationRelativeRandomEdges

/-! ### `Results/Weak/Relative/HigherMoments.lean` -/

#print axioms StrongKDesign.relIndependentSteps
#print axioms StrongKDesign.relKDesign
#print axioms StrongKDesign.relRandomEdge
#print axioms StrongKDesign.relMatching
#print axioms StrongKDesign.relMatchingRate
#print axioms StrongKDesign.relMatchingLinear
#print axioms StrongKDesign.relRandomEdgeMatchedAdd
#print axioms StrongKDesign.relRandomEdgeMatched
#print axioms StrongKDesign.IntervalProj.weakRelSweep

/-! ### `Results/Weak/Relative/HigherMomentsBoundary.lean` -/

#print axioms StrongKDesign.relRandomEdgeBoundary
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeOrder
#print axioms StrongKDesign.relRandomEdgeMatchedCut
#print axioms StrongKDesign.relRandomPairsLinear
#print axioms StrongKDesign.relGridRandomEdge
#print axioms StrongKDesign.relWindowsBoundary
#print axioms StrongKDesign.relGridBrickwork

/-! ### `Results/Weak/Relative/HigherMomentsBrickwork.lean` -/

#print axioms StrongKDesign.relBrickworkLinear

/-! ### `Results/Weak/Relative/EntryMoments.lean` -/

#print axioms StrongKDesign.entryMomentsOfRelative
#print axioms StrongKDesign.entryMomentsCircuit

/-! ### `Results/LowerBounds/ChainDepth.lean` -/

#print axioms StrongKDesign.chainDepthLower
#print axioms StrongKDesign.brickworkDepthLower
#print axioms StrongKDesign.chainRelLower
#print axioms StrongKDesign.chainRelDepthLower
#print axioms StrongKDesign.brickworkRelDepthLower

/-! ### `Results/LowerBounds/EveryCircuit.lean` -/

#print axioms StrongKDesign.strongDepthLowerSharp
#print axioms StrongKDesign.strongRelGatesLowerSharp
#print axioms StrongKDesign.strongRelDepthLowerSharp
#print axioms StrongKDesign.randomEdgeAdditiveLowerSharp
#print axioms StrongKDesign.randomEdgeRelativeLowerSharp
#print axioms StrongKDesign.randomEdgeStrongRelLowerSharp

/-! ### `Results/LowerBounds/GateCount.lean` -/

#print axioms StrongKDesign.gateCountLower
#print axioms StrongKDesign.matchingDepthLower
#print axioms StrongKDesign.weakDepthNecessary
#print axioms StrongKDesign.OrderLower.orderDepthLower
#print axioms StrongKDesign.OrderLower.orderGraphLower
#print axioms StrongKDesign.OrderLower.orderMatchingLower
#print axioms StrongKDesign.siteGatesErrorLower
#print axioms StrongKDesign.siteGatesErrorLowerFixed
#print axioms StrongKDesign.weakDepthErrorLower
#print axioms StrongKDesign.gateCountErrorLower

/-! ### `Results/LowerBounds/Geometry.lean` -/

#print axioms StrongDesign.gridDBrickworkDepthLower
#print axioms StrongKDesign.randomEdgeLower
#print axioms StrongKDesign.randomEdgeLowerComplete
#print axioms StrongKDesign.randomEdgeLowerStar
#print axioms StrongKDesign.randomEdgeLowerPath
#print axioms StrongKDesign.nestedCuts_design
#print axioms StrongKDesign.starSweepsLower

/-! ### `Results/LowerBounds/RelativeError.lean` -/

#print axioms StrongKDesign.mixedRandomBound
#print axioms StrongKDesign.mixedFixedBound
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeOrderLower
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeBoundaryLower
#print axioms StrongKDesign.RelativeOrder.relCutSizeOrderLower
#print axioms StrongKDesign.RelativeOrder.relCutOrderLower
#print axioms StrongKDesign.RelativeOrder.relSiteOrderLower
#print axioms StrongKDesign.RelativeOrder.relMatchingOrderLower

/-! ### `Results/LowerBounds/RelativeErrorBrickwork.lean` -/

#print axioms StrongKDesign.RelativeOrder.relBrickworkOrderLower

/-! ### `Results/LowerBounds/StrongRelativeOrder.lean` -/

#print axioms StrongKDesign.strongRelFixedOrder
#print axioms StrongKDesign.strongRelDepthOrder
#print axioms StrongKDesign.strongRelRandomPairsOrder
#print axioms StrongKDesign.strongRelCutOrder
#print axioms StrongKDesign.strongRelMinCutOrder

/-! ### `Results/LowerBounds/TwoDesignsSharp.lean` -/

#print axioms StrongDesign.twoDesignPerfectMatchingsLower
#print axioms StrongDesign.twoDesignPairsLower

/-! ### `Results/LowerBounds/WeakAdditiveBrickwork.lean` -/

#print axioms StrongKDesign.chainWeakDepthLower
#print axioms StrongKDesign.brickworkWeakDepthLower

/-! ### `Results/LowerBounds/WeakRelativeError.lean` -/

#print axioms StrongKDesign.relativeGatesLowerSharp
#print axioms StrongKDesign.relativeDepthLowerSharp
#print axioms StrongKDesign.relativeDepthLowerCircuit
#print axioms StrongKDesign.relativeDepthLowerMatchings
#print axioms StrongKDesign.relativeDesignPairsLower
#print axioms StrongKDesign.relativeDesignPairsLowerCount

/-! ### The design theorems prove the statements in `Results/` -/

example : StrongKDesign.WindowGap := StrongKDesign.windowGap
example : StrongKDesign.WindowProductGap := StrongKDesign.windowProductGap
example : StrongKDesign.RandomGateGap := StrongKDesign.randomGateGap
example : StrongKDesign.RandomGateGapUpper := StrongKDesign.randomGateGapUpper
example : StrongKDesign.TwoCopyWindowGap := StrongKDesign.twoCopyWindowGap
example : StrongKDesign.TwoCopyWindowProductGap := StrongKDesign.twoCopyWindowProductGap
example : StrongKDesign.BrickworkTwoCopyNorm := StrongKDesign.brickworkTwoCopyNorm
example : StrongKDesign.BrickworkExtremalTwoCopies := StrongKDesign.brickworkExtremalTwoCopies
example : StrongDesign.InfluenceUpper := StrongDesign.influenceUpper
example : StrongDesign.InfluenceLower := StrongDesign.influenceLower
example : StrongDesign.ConnectivityTheorem := StrongDesign.connectivityTheorem
example : StrongDesign.BlockCriterion := StrongDesign.blockCriterion
example : StrongDesign.InfluenceTime := StrongDesign.influenceTime
example : StrongDesign.StrongDesignUniversal := StrongDesign.strongDesignUniversal
example : StrongKDesign.DiameterDesign := StrongKDesign.diameterDesign
example : StrongKDesign.RepeatedSweepDesign := StrongKDesign.repeatedSweepDesign
example : StrongKDesign.ProfileK2 := StrongKDesign.profileK2
example : StrongKDesign.TwoDesignChosen := StrongKDesign.twoDesignChosen
example : StrongDesign.TwoDesignBrickwork := StrongDesign.twoDesignBrickwork
example : StrongDesign.TwoDesignRandomEdges := StrongDesign.twoDesignRandomEdges
example : StrongDesign.TwoDesignDiam := StrongDesign.twoDesignDiam
example : StrongDesign.TwoDesignAllToAll := StrongDesign.twoDesignAllToAll
example : StrongDesign.TwoDesignHypercube := StrongDesign.twoDesignHypercube
example : StrongDesign.TwoDesignStar := StrongDesign.twoDesignStar
example : StrongDesign.TwoDesignPath := StrongDesign.twoDesignPath
example : StrongDesign.TwoDesignGridRandom := StrongDesign.twoDesignGridRandom
example : StrongDesign.TwoDesignMatchings := StrongDesign.twoDesignMatchings
example : StrongDesign.TwoDesignPerfectMatchings := StrongDesign.twoDesignPerfectMatchings
example : StrongDesign.StrongDesignTreeModerate := StrongDesign.strongDesignTreeModerate
example : StrongDesign.StrongDesignTree := StrongDesign.strongDesignTree
example : StrongDesign.TreeDesignLower := StrongDesign.treeDesignLower
example : StrongKDesign.TreeSlowDesign := StrongDesign.TreeSlow.treeSlowDesign
example : StrongKDesign.CascadeLift := StrongKDesign.cascadeLift
example : StrongKDesign.QuadraticLift := StrongKDesign.quadraticLift
example : StrongKDesign.WindowsKDesign := StrongKDesign.windowsKDesign
example : StrongKDesign.SweepSharpDesign := StrongKDesign.sweepSharpDesign
example : StrongKDesign.PeriodicDesign := StrongKDesign.periodicDesign
example : StrongKDesign.RowDiam := StrongKDesign.rowDiam
example : StrongKDesign.PeriodicProfileDesign := StrongKDesign.periodicProfileDesign
example : StrongKDesign.Chosen.ChosenDesign := StrongKDesign.Chosen.chosenDesign
example : StrongKDesign.RowGrid := StrongKDesign.rowGrid
example : StrongKDesign.RowPathCycle := StrongKDesign.rowPathCycle
example : StrongKDesign.RowTree := StrongKDesign.rowTree
example : StrongKDesign.RowDaryTree := StrongKDesign.rowDaryTree
example : StrongKDesign.RowExpander := StrongKDesign.rowExpander
example : StrongKDesign.RandomEdgeMatchedLogLog := StrongKDesign.randomEdgeMatchedLogLog
example : StrongKDesign.RandomEdgeSharpLogLog := StrongKDesign.randomEdgeSharpLogLog
example : StrongKDesign.RandomEdgeSharpDesign := StrongKDesign.randomEdgeSharpDesign
example : StrongKDesign.RandomEdgeMatchedLogPoly := StrongKDesign.randomEdgeMatchedLogPoly
example : StrongKDesign.RandomEdgeMatchedDegAnyPoly := StrongKDesign.randomEdgeMatchedDegAnyPoly
example : StrongKDesign.RandomEdgeMatchedErrDivNConst := StrongKDesign.randomEdgeMatchedErrDivNConst
example : StrongKDesign.RandomEdgeExpansionConstCasc := StrongKDesign.randomEdgeExpansionConstCasc
example : StrongKDesign.RandomEdgeExpansionDegConstCasc := StrongKDesign.randomEdgeExpansionDegConstCasc
example : StrongKDesign.RandomEdgeDiamConstCasc := StrongKDesign.randomEdgeDiamConstCasc
example : StrongKDesign.RandomEdgeAllToAllConstCasc := StrongKDesign.randomEdgeAllToAllConstCasc
example : StrongKDesign.RandomEdgeStarConstCasc := StrongKDesign.randomEdgeStarConstCasc
example : StrongKDesign.MatchingDesign := StrongKDesign.matchingDesign
example : StrongKDesign.MatchingRelDesign := StrongKDesign.matchingRelDesign
example : StrongKDesign.RandomPairsRelDesign := StrongKDesign.randomPairsRelDesign
example : StrongKDesign.BrickworkRelDesign := StrongKDesign.brickworkRelDesign
example : StrongKDesign.StrongRelBrickworkOrder := StrongKDesign.strongRelBrickworkOrder
example : StrongKDesign.StrongRelMatchingOrder := StrongKDesign.strongRelMatchingOrder
example : StrongKDesign.StrongRelGridOrder := StrongKDesign.strongRelGridOrder
example : StrongKDesign.WeakToStrongRelative := StrongKDesign.weakToStrongRelative
example : StrongKDesign.StrongRelKDesign := StrongKDesign.strongRelKDesign
example : StrongKDesign.StrongRelRandomEdge := StrongKDesign.strongRelRandomEdge
example : StrongKDesign.GridBrickworkRelDesign := StrongKDesign.gridBrickworkRelDesign
example : StrongKDesign.StrongRelRandomEdgeGraph := StrongKDesign.strongRelRandomEdgeGraph
example : StrongKDesign.StrongRelRandomPairs := StrongKDesign.strongRelRandomPairs
example : StrongKDesign.MatchingRelOrder := StrongKDesign.matchingRelOrder
example : StrongKDesign.BrickworkRelOrder := StrongKDesign.brickworkRelOrder
example : ApproxDesign.RelativeImpliesWeak := ApproxDesign.relativeImpliesWeak
example : ApproxDesign.CoherentDoubling := ApproxDesign.coherentDoubling
example : ApproxDesign.CoherentIffStrongTwo := ApproxDesign.coherentIffStrongTwo
example : ApproxDesign.CoherentSeparation := ApproxDesign.coherentSeparation
example : ApproxDesign.AdditiveOfStrong := ApproxDesign.additiveOfStrong
example : ApproxDesign.StrongIffAdditive := ApproxDesign.strongIffAdditive
example : ApproxDesign.StrongIffAdditiveCircuit := ApproxDesign.strongIffAdditiveCircuit
example : ApproxDesign.AdditiveOfRelativeRoundTrip := ApproxDesign.additiveOfRelativeRoundTrip
example : ApproxDesign.AdditiveOfRelativeCircuit := ApproxDesign.additiveOfRelativeCircuit
example : ApproxDesign.AdditiveOfRelativeDepth := ApproxDesign.additiveOfRelativeDepth
example : StrongDesign.RelativeCriterion := StrongDesign.relativeCriterion
example : StrongDesign.RelativeConverse := StrongDesign.relativeConverse
example : StrongDesign.RelativeDesignFixedSchedule := StrongDesign.relativeDesignFixedSchedule
example : StrongDesign.RelativeDesignEdges := StrongDesign.relativeDesignEdges
example : StrongDesign.RelativeDesignTree := StrongDesign.relativeDesignTree
example : StrongDesign.RelativeDesignBrickwork1D := StrongDesign.relativeDesignBrickwork1D
example : ApproxDesign.MeanCollisionHaar := BlockEquilibration.Collision.meanCollisionHaar
example : ApproxDesign.CollisionOfRelativeDesign := BlockEquilibration.Collision.collisionOfRelativeDesign
example : ApproxDesign.AnticoncentrationRelative := BlockEquilibration.Collision.anticoncentrationRelative
example : ApproxDesign.AnticoncentrationRelativeLayers := BlockEquilibration.Collision.anticoncentrationRelativeLayers
example : ApproxDesign.AnticoncentrationRelativeRandomEdges :=
  BlockEquilibration.Collision.anticoncentrationRelativeRandomEdges
example : StrongKDesign.RelIndependentSteps := StrongKDesign.relIndependentSteps
example : StrongKDesign.RelKDesign := StrongKDesign.relKDesign
example : StrongKDesign.RelRandomEdge := StrongKDesign.relRandomEdge
example : StrongKDesign.RelMatching := StrongKDesign.relMatching
example : StrongKDesign.RelMatchingRate := StrongKDesign.relMatchingRate
example : StrongKDesign.RelMatchingLinear := StrongKDesign.relMatchingLinear
example : StrongKDesign.RelRandomEdgeMatchedAdd := StrongKDesign.relRandomEdgeMatchedAdd
example : StrongKDesign.RelRandomEdgeMatched := StrongKDesign.relRandomEdgeMatched
example : StrongKDesign.IntervalProj.WeakRelSweep := StrongKDesign.IntervalProj.weakRelSweep
example : StrongKDesign.RelBrickworkLinear := StrongKDesign.relBrickworkLinear
example : StrongKDesign.RelRandomEdgeBoundary := StrongKDesign.relRandomEdgeBoundary
example : StrongKDesign.RelRandomEdgeOrder := StrongKDesign.RelativeOrder.relRandomEdgeOrder
example : StrongKDesign.RelRandomEdgeMatchedCut := StrongKDesign.relRandomEdgeMatchedCut
example : StrongKDesign.RelRandomPairsLinear := StrongKDesign.relRandomPairsLinear
example : StrongKDesign.RelGridRandomEdge := StrongKDesign.relGridRandomEdge
example : StrongKDesign.RelWindowsBoundary := StrongKDesign.relWindowsBoundary
example : StrongKDesign.RelGridBrickwork := StrongKDesign.relGridBrickwork
example : StrongKDesign.EntryMomentsOfRelative := StrongKDesign.entryMomentsOfRelative
example : StrongKDesign.EntryMomentsCircuit := StrongKDesign.entryMomentsCircuit
example : StrongKDesign.ChainDepthLower := StrongKDesign.chainDepthLower
example : StrongKDesign.BrickworkDepthLower := StrongKDesign.brickworkDepthLower
example : StrongKDesign.ChainRelLower := StrongKDesign.chainRelLower
example : StrongKDesign.ChainRelDepthLower := StrongKDesign.chainRelDepthLower
example : StrongKDesign.BrickworkRelDepthLower := StrongKDesign.brickworkRelDepthLower
example : StrongKDesign.StrongDepthLowerSharp := StrongKDesign.strongDepthLowerSharp
example : StrongKDesign.StrongRelGatesLowerSharp := StrongKDesign.strongRelGatesLowerSharp
example : StrongKDesign.StrongRelDepthLowerSharp := StrongKDesign.strongRelDepthLowerSharp
example : StrongKDesign.RandomEdgeAdditiveLowerSharp := StrongKDesign.randomEdgeAdditiveLowerSharp
example : StrongKDesign.RandomEdgeRelativeLowerSharp := StrongKDesign.randomEdgeRelativeLowerSharp
example : StrongKDesign.RandomEdgeStrongRelLowerSharp := StrongKDesign.randomEdgeStrongRelLowerSharp
example : StrongKDesign.GateCountLower := StrongKDesign.gateCountLower
example : StrongKDesign.MatchingDepthLower := StrongKDesign.matchingDepthLower
example : StrongKDesign.WeakDepthNecessary := StrongKDesign.weakDepthNecessary
example : StrongKDesign.OrderDepthLower := StrongKDesign.OrderLower.orderDepthLower
example : StrongKDesign.OrderGraphLower := StrongKDesign.OrderLower.orderGraphLower
example : StrongKDesign.OrderMatchingLower := StrongKDesign.OrderLower.orderMatchingLower
example : StrongKDesign.SiteGatesErrorLower := StrongKDesign.siteGatesErrorLower
example : StrongKDesign.SiteGatesErrorLowerFixed := StrongKDesign.siteGatesErrorLowerFixed
example : StrongKDesign.WeakDepthErrorLower := StrongKDesign.weakDepthErrorLower
example : StrongKDesign.GateCountErrorLower := StrongKDesign.gateCountErrorLower
example : StrongDesign.GridDBrickworkDepthLower := StrongDesign.gridDBrickworkDepthLower
example : StrongKDesign.RandomEdgeLower := StrongKDesign.randomEdgeLower
example : StrongKDesign.RandomEdgeLowerComplete := StrongKDesign.randomEdgeLowerComplete
example : StrongKDesign.RandomEdgeLowerStar := StrongKDesign.randomEdgeLowerStar
example : StrongKDesign.RandomEdgeLowerPath := StrongKDesign.randomEdgeLowerPath
example : StrongKDesign.NestedCutsDesign := StrongKDesign.nestedCuts_design
example : StrongKDesign.StarSweepsLower := StrongKDesign.starSweepsLower
example : StrongKDesign.MixedRandomBound := StrongKDesign.mixedRandomBound
example : StrongKDesign.MixedFixedBound := StrongKDesign.mixedFixedBound
example : StrongKDesign.RelRandomEdgeOrderLower := StrongKDesign.RelativeOrder.relRandomEdgeOrderLower
example : StrongKDesign.RelRandomEdgeBoundaryLower := StrongKDesign.RelativeOrder.relRandomEdgeBoundaryLower
example : StrongKDesign.RelCutSizeOrderLower := StrongKDesign.RelativeOrder.relCutSizeOrderLower
example : StrongKDesign.RelCutOrderLower := StrongKDesign.RelativeOrder.relCutOrderLower
example : StrongKDesign.RelSiteOrderLower := StrongKDesign.RelativeOrder.relSiteOrderLower
example : StrongKDesign.RelMatchingOrderLower := StrongKDesign.RelativeOrder.relMatchingOrderLower
example : StrongKDesign.RelBrickworkOrderLower := StrongKDesign.RelativeOrder.relBrickworkOrderLower
example : StrongKDesign.StrongRelFixedOrder := StrongKDesign.strongRelFixedOrder
example : StrongKDesign.StrongRelDepthOrder := StrongKDesign.strongRelDepthOrder
example : StrongKDesign.StrongRelRandomPairsOrder := StrongKDesign.strongRelRandomPairsOrder
example : StrongKDesign.StrongRelCutOrder := StrongKDesign.strongRelCutOrder
example : StrongKDesign.StrongRelMinCutOrder := StrongKDesign.strongRelMinCutOrder
example : StrongDesign.TwoDesignPerfectMatchingsLower := StrongDesign.twoDesignPerfectMatchingsLower
example : StrongDesign.TwoDesignPairsLower := StrongDesign.twoDesignPairsLower
example : StrongKDesign.ChainWeakDepthLower := StrongKDesign.chainWeakDepthLower
example : StrongKDesign.BrickworkWeakDepthLower := StrongKDesign.brickworkWeakDepthLower
example : StrongKDesign.RelativeGatesLowerSharp := StrongKDesign.relativeGatesLowerSharp
example : StrongKDesign.RelativeDepthLowerSharp := StrongKDesign.relativeDepthLowerSharp
example : StrongKDesign.RelativeDepthLowerCircuit := StrongKDesign.relativeDepthLowerCircuit
example : StrongKDesign.RelativeDepthLowerMatchings := StrongKDesign.relativeDepthLowerMatchings
example : StrongKDesign.RelativeDesignPairsLower := StrongKDesign.relativeDesignPairsLower
example : StrongKDesign.RelativeDesignPairsLowerCount := StrongKDesign.relativeDesignPairsLowerCount

-- statements of headline theorems (types), to diff before/after
#check @ExactEntropyStatement.theorem1Lim
#check @NoisyA.theoremA_b
