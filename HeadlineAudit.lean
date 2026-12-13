import Architectures
import ExactEntropy
import EntropyRates
import Noisy
import Architectures.Brickwork.BrickworkFree
import Architectures.AllToAll.Annealed.Assembly
import Architectures.AllToAll.Witness.Assembly
import StrongKDesign.ArbGapPinchFree
import Architectures.Expander.ExpanderSingleLogFree
import Architectures.RandomEdges.RandomEdgeExpanderFree

/-!
# Headline audit: the 52 headline theorems

The headline theorems of the main-line projects (list and informal statements: `README.md`) with their axioms,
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
#print axioms StrongKDesign.brickworkKDepthGap
#print axioms StrongKDesign.brickworkKSweepsGap
#print axioms StrongKDesign.allToAllKDesignAnnealed
#print axioms StrongKDesign.allToAllKDesignWitness
#print axioms StrongKDesign.arbWindowsKGapP
#print axioms StrongKDesign.expanderGraphKGapS
#print axioms StrongKDesign.expanderGraphKGapAll
#print axioms StrongKDesign.randomEdgeExpanderKGapAll
example : StrongKDesign.BrickworkKDepthGap := StrongKDesign.brickworkKDepthGap
example : StrongKDesign.BrickworkKSweepsGap := StrongKDesign.brickworkKSweepsGap
example : StrongKDesign.AllToAllKDesignAnnealed := StrongKDesign.allToAllKDesignAnnealed
example : StrongKDesign.AllToAllKDesignWitness := StrongKDesign.allToAllKDesignWitness
example : StrongKDesign.ArbWindowsKGapP := StrongKDesign.arbWindowsKGapP
example : StrongKDesign.ExpanderGraphKGapS := StrongKDesign.expanderGraphKGapS
example : StrongKDesign.ExpanderGraphKGapAll := StrongKDesign.expanderGraphKGapAll
example : StrongKDesign.RandomEdgeExpanderKGapAll := StrongKDesign.randomEdgeExpanderKGapAll
-- statements of headline theorems (types), to diff before/after
#check @ExactEntropyStatement.theorem1Lim
#check @NoisyA.theoremA_b
