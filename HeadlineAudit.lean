import Architectures
import ExactEntropy
import EntropyRates
import Noisy
import PathGap
import StrongKDesign.ArbGapPinchFree
import StrongKDesign.SweepSharp.Headline
import StrongKDesign.Middle.PathGapValue
import StrongKDesign.RandomEdge.LogLog.Main
import StrongKDesign.RandomEdge.MatchedLog.ErrDivN
import Architectures.RandomEdges.MatchedExpander

/-!
# Headline audit

A selection of headline theorems of the main-line projects with their axioms,
and the statements of some of them.  `theorem4` is proved in `EntropyRates`, hence the import.  Every
`#print axioms` line must read `[propext, Classical.choice, Quot.sound]`.  The Statement files fix the statements
(they are the audit surface; the `example` lines check that the `StrongKDesign` proofs prove the Props of their
Statement files).  Headline theorems in `Misc/` are audited in `MiscAudit.lean`.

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
#print axioms StrongKDesign.windowsKDesign
#print axioms StrongKDesign.sweepSharpDesign
#print axioms StrongKDesign.rowExpander
#print axioms StrongKDesign.rowGrid
#print axioms StrongKDesign.randomEdgeMatchedLogConstCasc
#print axioms StrongKDesign.randomEdgeMatchedDegAnyConstCasc
#print axioms StrongKDesign.randomEdgeMatchedLogLog
#print axioms StrongKDesign.randomEdgeMatchedErrDivNConst
#print axioms StrongKDesign.randomEdgeExpansionConstCasc
#print axioms StrongKDesign.randomEdgeExpansionDegConstCasc
#print axioms StrongKDesign.randomEdgeAllToAllConstCasc
#print axioms StrongKDesign.randomEdgeStarConstCasc
#print axioms StrongKDesign.randomEdgeDiamConstCasc
example : StrongKDesign.WindowsKDesign := StrongKDesign.windowsKDesign
example : StrongKDesign.SweepSharpDesign := StrongKDesign.sweepSharpDesign
example : StrongKDesign.RowExpander := StrongKDesign.rowExpander
example : StrongKDesign.RowGrid := StrongKDesign.rowGrid
example : StrongKDesign.RandomEdgeMatchedLogConstCasc := StrongKDesign.randomEdgeMatchedLogConstCasc
example : StrongKDesign.RandomEdgeMatchedDegAnyConstCasc := StrongKDesign.randomEdgeMatchedDegAnyConstCasc
example : StrongKDesign.RandomEdgeMatchedLogLog := StrongKDesign.randomEdgeMatchedLogLog
example : StrongKDesign.RandomEdgeMatchedErrDivNConst := StrongKDesign.randomEdgeMatchedErrDivNConst
example : StrongKDesign.RandomEdgeExpansionConstCasc := StrongKDesign.randomEdgeExpansionConstCasc
example : StrongKDesign.RandomEdgeExpansionDegConstCasc := StrongKDesign.randomEdgeExpansionDegConstCasc
example : StrongKDesign.RandomEdgeAllToAllConstCasc := StrongKDesign.randomEdgeAllToAllConstCasc
example : StrongKDesign.RandomEdgeStarConstCasc := StrongKDesign.randomEdgeStarConstCasc
example : StrongKDesign.RandomEdgeDiamConstCasc := StrongKDesign.randomEdgeDiamConstCasc
-- statements of headline theorems (types), to diff before/after
#check @ExactEntropyStatement.theorem1Lim
#check @NoisyA.theoremA_b
