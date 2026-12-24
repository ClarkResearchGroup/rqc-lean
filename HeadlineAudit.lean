import Architectures
import ExactEntropy
import EntropyRates
import Noisy
import PathGap
import Architectures.Brickwork.BrickworkFree
import StrongKDesign.ArbGapPinchFree
import StrongKDesign.Middle.PathGapValue
import StrongKDesign.RandomEdge.LogLog.Main
import StrongKDesign.RandomEdge.MatchedLog.ErrDivN
import Architectures.Expander.ExpanderSingleLogFree
import Architectures.RandomEdges.MatchedExpander

/-!
# Headline audit

A selection of headline theorems of the main-line projects with their axioms,
and the statements of some of them.  `theorem4` is proved in `EntropyRates`, hence the import.  Every
`#print axioms` line must read `[propext, Classical.choice, Quot.sound]`.  The Statement files fix the statements
(they are the audit surface; the `example` lines check that the `StrongKDesign` proofs prove the Props of their
Statement files).  Headline theorems that moved to `Misc/` are audited in `MiscAudit.lean`.

This file is a non-default target (`lake build HeadlineAudit`).  To compare against the recorded output, run
`lake env lean HeadlineAudit.lean > /tmp/headline.txt` after a build and `diff HeadlineAudit.expected /tmp/headline.txt`;
the diff must be empty (the output must match `HeadlineAudit.expected`).
-/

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
#print axioms StrongKDesign.pathGap_eq
#print axioms StrongKDesign.brickworkKDepthGap
#print axioms StrongKDesign.brickworkKSweepsGap
#print axioms StrongKDesign.arbWindowsKGapP
#print axioms StrongKDesign.expanderGraphKGapS
#print axioms StrongKDesign.expanderGraphKGapAll
#print axioms StrongKDesign.randomEdgeMatchedLog
#print axioms StrongKDesign.randomEdgeMatchedLogConst
#print axioms StrongKDesign.randomEdgeMatchedLogLog
#print axioms StrongKDesign.randomEdgeMatchedErrDivNConst
#print axioms StrongKDesign.randomEdgeExpansion
#print axioms StrongKDesign.randomEdgeExpansionConst
#print axioms StrongKDesign.randomEdgeExpansionDeg
#print axioms StrongKDesign.randomEdgeExpansionDegConst
#print axioms StrongKDesign.randomEdgeAllToAll
#print axioms StrongKDesign.randomEdgeAllToAllConst
#print axioms StrongKDesign.randomEdgeStar
#print axioms StrongKDesign.randomEdgeStarConst
#print axioms StrongKDesign.randomEdgeDiam
#print axioms StrongKDesign.randomEdgeDiamConst
#print axioms StrongKDesign.randomEdgeMatchedExpanderEx
#print axioms StrongKDesign.randomEdgeMatchedExpanderExConst
example : StrongKDesign.BrickworkKDepthGap := StrongKDesign.brickworkKDepthGap
example : StrongKDesign.BrickworkKSweepsGap := StrongKDesign.brickworkKSweepsGap
example : StrongKDesign.ArbWindowsKGapP := StrongKDesign.arbWindowsKGapP
example : StrongKDesign.ExpanderGraphKGapS := StrongKDesign.expanderGraphKGapS
example : StrongKDesign.ExpanderGraphKGapAll := StrongKDesign.expanderGraphKGapAll
example : StrongKDesign.RandomEdgeMatchedLogConst := StrongKDesign.randomEdgeMatchedLogConst
example : StrongKDesign.RandomEdgeMatchedLogLog := StrongKDesign.randomEdgeMatchedLogLog
example : StrongKDesign.RandomEdgeMatchedErrDivNConst := StrongKDesign.randomEdgeMatchedErrDivNConst
example : StrongKDesign.RandomEdgeExpansion := StrongKDesign.randomEdgeExpansion
example : StrongKDesign.RandomEdgeExpansionConst := StrongKDesign.randomEdgeExpansionConst
example : StrongKDesign.RandomEdgeExpansionDeg := StrongKDesign.randomEdgeExpansionDeg
example : StrongKDesign.RandomEdgeExpansionDegConst := StrongKDesign.randomEdgeExpansionDegConst
example : StrongKDesign.RandomEdgeAllToAll := StrongKDesign.randomEdgeAllToAll
example : StrongKDesign.RandomEdgeAllToAllConst := StrongKDesign.randomEdgeAllToAllConst
example : StrongKDesign.RandomEdgeStar := StrongKDesign.randomEdgeStar
example : StrongKDesign.RandomEdgeStarConst := StrongKDesign.randomEdgeStarConst
example : StrongKDesign.RandomEdgeDiam := StrongKDesign.randomEdgeDiam
example : StrongKDesign.RandomEdgeDiamConst := StrongKDesign.randomEdgeDiamConst
example : StrongKDesign.RandomEdgeMatchedExpanderEx := StrongKDesign.randomEdgeMatchedExpanderEx
example : StrongKDesign.RandomEdgeMatchedExpanderExConst := StrongKDesign.randomEdgeMatchedExpanderExConst
-- statements of headline theorems (types), to diff before/after
#check @ExactEntropyStatement.theorem1Lim
#check @NoisyA.theoremA_b
