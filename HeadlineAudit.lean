import Architectures
import ExactEntropy
import EntropyRates
import LowerBounds
import Noisy
import PathGap
import StrongDesign
import StrongKDesign
import Trees

/-!
# Headline audit

The headline theorems of the main-line projects with their axioms. For unitary designs these are all the main-line theorems that
the root `README.md` names, in the same order; a theorem that is added to or removed from those sections of the README is
added or removed here as well. `theorem4` is proved in `EntropyRates`, hence the import.  Every
`#print axioms` line must read `[propext, Classical.choice, Quot.sound]`.  The Statement files fix the statements
(they are the audit surface; the `example` lines check that the proofs of the design theorems prove the Props of their
Statement files).  Headline theorems in `Misc/` are audited in `MiscAudit.lean`.

This file is a non-default target (`lake build HeadlineAudit`).  To compare against the recorded output, run
`lake env lean HeadlineAudit.lean > /tmp/headline.txt` after a build and `diff HeadlineAudit.expected /tmp/headline.txt`;
the diff must be empty (the output must match `HeadlineAudit.expected`).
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

/-! ### 2-designs in arbitrary geometries -/

#print axioms StrongDesign.twoDesignBrickwork
#print axioms StrongDesign.gridDBrickworkDepthLower
#print axioms StrongDesign.twoDesignHypercube
#print axioms StrongDesign.strongDesignUniversal
#print axioms StrongDesign.twoDesignRandomEdges
#print axioms StrongDesign.twoDesignAllToAll
#print axioms StrongDesign.twoDesignDiam
#print axioms StrongDesign.influenceUpper
#print axioms StrongDesign.influenceLower
#print axioms StrongDesign.connectivityTheorem
#print axioms StrongDesign.blockCriterion
#print axioms StrongDesign.influenceTime
#print axioms StrongDesign.relativeCriterion
#print axioms StrongDesign.relativeConverse
#print axioms StrongDesign.relativeDesignFixedSchedule
#print axioms StrongKDesign.profileK2
#print axioms StrongKDesign.diameterDesign
#print axioms StrongKDesign.repeatedSweepDesign
#print axioms StrongKDesign.twoDesignChosen
#print axioms StrongDesign.twoDesignMatchings

/-! ### Random edges of a complete d-ary tree -/

#print axioms StrongDesign.strongDesignTreeModerate
#print axioms StrongDesign.strongDesignTree
#print axioms StrongDesign.treeDesignLower

/-! ### k-designs for k ≥ 3 -/

#print axioms StrongKDesign.pathGapGe_value
#print axioms StrongKDesign.cascadeLift
#print axioms StrongKDesign.randomEdgeMatchedLogLog
#print axioms StrongKDesign.randomEdgeExpansionConstCasc
#print axioms StrongKDesign.randomEdgeAllToAllConstCasc
#print axioms StrongKDesign.randomEdgeStarConstCasc
#print axioms StrongKDesign.randomEdgeExpansionDegConstCasc
#print axioms StrongKDesign.randomEdgeDiamConstCasc
#print axioms StrongKDesign.randomEdgeMatchedLogConstCasc
#print axioms StrongKDesign.randomEdgeMatchedErrDivNConst
#print axioms StrongKDesign.randomEdgeMatchedDegAnyConstCasc
#print axioms StrongKDesign.windowsKDesign

/-! ### Total cost k log(2k), and lower bounds -/

#print axioms StrongKDesign.periodicDesign
#print axioms StrongKDesign.periodicProfileDesign
#print axioms StrongKDesign.rowDiam
#print axioms StrongKDesign.rowPathCycle
#print axioms StrongKDesign.rowTree
#print axioms StrongKDesign.rowDaryTree
#print axioms StrongKDesign.rowExpander
#print axioms StrongKDesign.rowGrid
#print axioms StrongKDesign.Chosen.chosenDesign
#print axioms StrongKDesign.Chosen.chosenRowTree
#print axioms StrongKDesign.Chosen.chosenRowExpander
#print axioms StrongKDesign.Chosen.chosenRowComplete
#print axioms StrongKDesign.matchingDesign
#print axioms StrongKDesign.sweepSharpDesign
#print axioms StrongKDesign.gateCountLower
#print axioms StrongKDesign.matchingDepthLower
#print axioms StrongKDesign.OrderLower.orderDepthLower
#print axioms StrongKDesign.OrderLower.orderGraphLower
#print axioms StrongKDesign.OrderLower.orderMatchingLower
#print axioms StrongKDesign.randomEdgeLower
#print axioms StrongKDesign.randomEdgeLowerComplete
#print axioms StrongKDesign.randomEdgeLowerStar
#print axioms StrongKDesign.randomEdgeLowerPath
#print axioms StrongKDesign.nestedCuts_design
#print axioms StrongDesign.TreeSlow.treeSlowDesign

/-! ### Strong k-designs with relative error -/

#print axioms StrongKDesign.matchingRelDesign
#print axioms StrongKDesign.brickworkRelDesign
#print axioms StrongKDesign.matchingRelOrder
#print axioms StrongKDesign.brickworkRelOrder

/-! ### Weak k-designs -/

#print axioms StrongKDesign.relKDesign
#print axioms StrongKDesign.relKDesignAdaptive
#print axioms StrongKDesign.relRandomEdge
#print axioms StrongKDesign.relRandomEdgeAdaptive
#print axioms StrongKDesign.relRandomEdgeMatched
#print axioms StrongKDesign.relRandomEdgeMatchedAdd
#print axioms StrongKDesign.IntervalProj.weakRelSweep
#print axioms StrongKDesign.RelativeOrder.relRandomEdgeOrderLower
#print axioms StrongKDesign.mixedFixedBound
#print axioms StrongKDesign.mixedRandomBound
#print axioms StrongKDesign.weakDepthNecessary

/-! ### The design theorems prove the statements of their Statement files -/

example : StrongDesign.TwoDesignBrickwork := StrongDesign.twoDesignBrickwork
example : StrongDesign.GridDBrickworkDepthLower := StrongDesign.gridDBrickworkDepthLower
example : StrongDesign.TwoDesignHypercube := StrongDesign.twoDesignHypercube
example : StrongDesign.StrongDesignUniversal := StrongDesign.strongDesignUniversal
example : StrongDesign.TwoDesignRandomEdges := StrongDesign.twoDesignRandomEdges
example : StrongDesign.TwoDesignAllToAll := StrongDesign.twoDesignAllToAll
example : StrongDesign.TwoDesignDiam := StrongDesign.twoDesignDiam
example : StrongDesign.InfluenceUpper := StrongDesign.influenceUpper
example : StrongDesign.InfluenceLower := StrongDesign.influenceLower
example : StrongDesign.ConnectivityTheorem := StrongDesign.connectivityTheorem
example : StrongDesign.BlockCriterion := StrongDesign.blockCriterion
example : StrongDesign.InfluenceTime := StrongDesign.influenceTime
example : StrongDesign.RelativeCriterion := StrongDesign.relativeCriterion
example : StrongDesign.RelativeConverse := StrongDesign.relativeConverse
example : StrongDesign.RelativeDesignFixedSchedule := StrongDesign.relativeDesignFixedSchedule
example : StrongKDesign.ProfileK2 := StrongKDesign.profileK2
example : StrongKDesign.DiameterDesign := StrongKDesign.diameterDesign
example : StrongKDesign.RepeatedSweepDesign := StrongKDesign.repeatedSweepDesign
example : StrongKDesign.TwoDesignChosen := StrongKDesign.twoDesignChosen
example : StrongDesign.TwoDesignMatchings := StrongDesign.twoDesignMatchings
example : StrongDesign.StrongDesignTreeModerate := StrongDesign.strongDesignTreeModerate
example : StrongDesign.StrongDesignTree := StrongDesign.strongDesignTree
example : StrongDesign.TreeDesignLower := StrongDesign.treeDesignLower
example : StrongKDesign.CascadeLift := StrongKDesign.cascadeLift
example : StrongKDesign.RandomEdgeMatchedLogLog := StrongKDesign.randomEdgeMatchedLogLog
example : StrongKDesign.RandomEdgeExpansionConstCasc := StrongKDesign.randomEdgeExpansionConstCasc
example : StrongKDesign.RandomEdgeAllToAllConstCasc := StrongKDesign.randomEdgeAllToAllConstCasc
example : StrongKDesign.RandomEdgeStarConstCasc := StrongKDesign.randomEdgeStarConstCasc
example : StrongKDesign.RandomEdgeExpansionDegConstCasc := StrongKDesign.randomEdgeExpansionDegConstCasc
example : StrongKDesign.RandomEdgeDiamConstCasc := StrongKDesign.randomEdgeDiamConstCasc
example : StrongKDesign.RandomEdgeMatchedLogConstCasc := StrongKDesign.randomEdgeMatchedLogConstCasc
example : StrongKDesign.RandomEdgeMatchedErrDivNConst := StrongKDesign.randomEdgeMatchedErrDivNConst
example : StrongKDesign.RandomEdgeMatchedDegAnyConstCasc := StrongKDesign.randomEdgeMatchedDegAnyConstCasc
example : StrongKDesign.WindowsKDesign := StrongKDesign.windowsKDesign
example : StrongKDesign.PeriodicDesign := StrongKDesign.periodicDesign
example : StrongKDesign.PeriodicProfileDesign := StrongKDesign.periodicProfileDesign
example : StrongKDesign.RowDiam := StrongKDesign.rowDiam
example : StrongKDesign.RowPathCycle := StrongKDesign.rowPathCycle
example : StrongKDesign.RowTree := StrongKDesign.rowTree
example : StrongKDesign.RowDaryTree := StrongKDesign.rowDaryTree
example : StrongKDesign.RowExpander := StrongKDesign.rowExpander
example : StrongKDesign.RowGrid := StrongKDesign.rowGrid
example : StrongKDesign.Chosen.ChosenDesign := StrongKDesign.Chosen.chosenDesign
example : StrongKDesign.Chosen.ChosenRowTree := StrongKDesign.Chosen.chosenRowTree
example : StrongKDesign.Chosen.ChosenRowExpander := StrongKDesign.Chosen.chosenRowExpander
example : StrongKDesign.Chosen.ChosenRowComplete := StrongKDesign.Chosen.chosenRowComplete
example : StrongKDesign.MatchingDesign := StrongKDesign.matchingDesign
example : StrongKDesign.SweepSharpDesign := StrongKDesign.sweepSharpDesign
example : StrongKDesign.GateCountLower := StrongKDesign.gateCountLower
example : StrongKDesign.MatchingDepthLower := StrongKDesign.matchingDepthLower
example : StrongKDesign.OrderDepthLower := StrongKDesign.OrderLower.orderDepthLower
example : StrongKDesign.OrderGraphLower := StrongKDesign.OrderLower.orderGraphLower
example : StrongKDesign.OrderMatchingLower := StrongKDesign.OrderLower.orderMatchingLower
example : StrongKDesign.RandomEdgeLower := StrongKDesign.randomEdgeLower
example : StrongKDesign.RandomEdgeLowerComplete := StrongKDesign.randomEdgeLowerComplete
example : StrongKDesign.RandomEdgeLowerStar := StrongKDesign.randomEdgeLowerStar
example : StrongKDesign.RandomEdgeLowerPath := StrongKDesign.randomEdgeLowerPath
example : StrongKDesign.NestedCutsDesign := StrongKDesign.nestedCuts_design
example : StrongKDesign.TreeSlowDesign := StrongDesign.TreeSlow.treeSlowDesign
example : StrongKDesign.MatchingRelDesign := StrongKDesign.matchingRelDesign
example : StrongKDesign.BrickworkRelDesign := StrongKDesign.brickworkRelDesign
example : StrongKDesign.MatchingRelOrder := StrongKDesign.matchingRelOrder
example : StrongKDesign.BrickworkRelOrder := StrongKDesign.brickworkRelOrder
example : StrongKDesign.RelKDesign := StrongKDesign.relKDesign
example : StrongKDesign.RelKDesignAdaptive := StrongKDesign.relKDesignAdaptive
example : StrongKDesign.RelRandomEdge := StrongKDesign.relRandomEdge
example : StrongKDesign.RelRandomEdgeAdaptive := StrongKDesign.relRandomEdgeAdaptive
example : StrongKDesign.RelRandomEdgeMatched := StrongKDesign.relRandomEdgeMatched
example : StrongKDesign.RelRandomEdgeMatchedAdd := StrongKDesign.relRandomEdgeMatchedAdd
example : StrongKDesign.IntervalProj.WeakRelSweep := StrongKDesign.IntervalProj.weakRelSweep
example : StrongKDesign.RelRandomEdgeOrderLower := StrongKDesign.RelativeOrder.relRandomEdgeOrderLower
example : StrongKDesign.MixedFixedBound := StrongKDesign.mixedFixedBound
example : StrongKDesign.MixedRandomBound := StrongKDesign.mixedRandomBound
example : StrongKDesign.WeakDepthNecessary := StrongKDesign.weakDepthNecessary

-- statements of headline theorems (types), to diff before/after
#check @ExactEntropyStatement.theorem1Lim
#check @NoisyA.theoremA_b
