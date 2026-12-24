import ExactEntropy
import EntropyRates
import PcgLean
import Noisy
import PathGap

/-!
# Headline audit: the 48 headline theorems

The 48 headline theorems of the projects with their axioms, and the statements of three of them.  Informal statements:
`docs/theorems/` and, for the six `PathGap` theorems, `HigherMoment/PathGap/README.md`.  `theorem3`, `theorem3'`,
`theorem4`, `theoremConc` and `theoremConc2` are proved in `EntropyRates`, hence the import.  Every `#print axioms`
line must read `[propext, Classical.choice, Quot.sound]`.  The Statement files fix the statements of the other 44 (they
are the audit surface).

This file is a non-default target (`lake build HeadlineAudit`).  To compare against the recorded output, run
`lake env lean HeadlineAudit.lean > /tmp/headline.txt` after a build and
`diff HeadlineAudit.expected /tmp/headline.txt`; the diff must be empty
(the output must match `HeadlineAudit.expected`).
-/

open ExactEntropyStatement in
#print axioms theorem1
#print axioms ExactEntropyStatement.theorem2
#print axioms ExactEntropyStatement.theorem3
#print axioms ExactEntropyStatement.theorem3'
#print axioms ExactEntropyStatement.theorem4
#print axioms ExactEntropyStatement.theoremVar1
#print axioms ExactEntropyStatement.theoremVar2
#print axioms ExactEntropyStatement.theoremVar1_final
#print axioms ExactEntropyStatement.theoremVar2_final
#print axioms ExactEntropyStatement.theoremVar2'_final
#print axioms ExactEntropyStatement.theoremVar3_final
#print axioms ExactEntropyStatement.theoremConc
#print axioms ExactEntropyStatement.theoremConc2
#print axioms ExactEntropyStatement.theoremConc3
#print axioms ExactEntropyStatement.theoremMeanAllTau
#print axioms ExactEntropyStatement.theorem1Lim
#print axioms ExactEntropyStatement.PoincareU'_iff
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
#print axioms NoisyStatement.Ex_trace_sq_of_P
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
#print axioms PCG.thm11
#print axioms PCG.thm11_of_cert
#print axioms PCG.thm11_q2
#print axioms PathGap.gapTheorem
#print axioms PathGap.pathGapTheorem
#print axioms PathGap.brickworkTheorem
#print axioms PathGap.Qubit.qubitGapTheorem
#print axioms PathGap.Qubit.qubitPathGapTheorem
#print axioms PathGap.Qubit.qubitBrickworkTheorem
-- statements of headline theorems (types), to diff before/after
#check @ExactEntropyStatement.theorem1Lim
#check @PCG.thm11_q2
#check @NoisyA.theoremA_b
