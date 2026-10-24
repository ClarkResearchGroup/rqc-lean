import EntropyRates.ConcProof
import EntropyRates.ConcProof2
import EntropyRates.Final.Main
import EntropyRates.Final.PhiGap
import EntropyRates.Final.Profiles
import EntropyRates.Proof
import EntropyRates.Rate.CovB
import EntropyRates.Rate.CovComp
import EntropyRates.Rate.CovCompT
import EntropyRates.Rate.Decomp
import EntropyRates.Rate.Defs
import EntropyRates.Rate.Diag4
import EntropyRates.Rate.ExactCov
import EntropyRates.Rate.Main
import EntropyRates.Rate.Master1
import EntropyRates.Rate.OneStep2
import EntropyRates.Rate.ZStep
import EntropyRates.Rate.Zeta4Moment
import EntropyRates.Rate2.Brown2
import EntropyRates.Rate2.BrownExp
import EntropyRates.Rate2.Bulk
import EntropyRates.Rate2.Comp2
import EntropyRates.Rate2.Comp2Bulk
import EntropyRates.Rate2.Cubic
import EntropyRates.Rate2.Defs
import EntropyRates.Rate2.Deriv3
import EntropyRates.Rate2.Deriv3a
import EntropyRates.Rate2.Deriv3b
import EntropyRates.Rate2.ExactT2
import EntropyRates.Rate2.ExpPoly
import EntropyRates.Rate2.HaarMoments3
import EntropyRates.Rate2.Main
import EntropyRates.Rate2.Master2
import EntropyRates.Rate2.O3
import EntropyRates.Rate2.O3Data
import EntropyRates.Rate2.O3Ident
import EntropyRates.Rate2.OneStep3
import EntropyRates.Rate2.Weights2
import EntropyRates.Rate3.Boundary
import EntropyRates.Rate3.BoundaryG
import EntropyRates.Rate3.BoundaryGAux
import EntropyRates.Rate3.Brackets
import EntropyRates.Rate3.Bulk
import EntropyRates.Rate3.BulkInst
import EntropyRates.Rate3.BulkInstScalar
import EntropyRates.Rate3.Comparisons
import EntropyRates.Rate3.Defs
import EntropyRates.Rate3.Drift
import EntropyRates.Rate3.Main
import EntropyRates.Rate3.Mean
import EntropyRates.Rate3.Regroup
import EntropyRates.Rate3.Sums
import EntropyRates.Rate3.Theta
import EntropyRates.Rate4.Absorb
import EntropyRates.Rate4.Cubic
import EntropyRates.Rate4.Defs
import EntropyRates.Rate4.Envelope
import EntropyRates.Rate4.Holder
import EntropyRates.Rate4.LogZ
import EntropyRates.Rate4.LogZStep
import EntropyRates.Rate4.Main
import EntropyRates.Rate4.Pointwise
import EntropyRates.Rate4.Renyi
import EntropyRates.Rate4.XiBound
import EntropyRates.Tools.DiagMomentClosedForms

/-!
# EntropyRates: the rate notes for the mean entropy of the random walk, concentration included

Umbrella file; imports every module of the library.

`EntropyRates` is the leaf of the project libraries: it imports `RqcLean` and `ExactEntropy` and is imported by nothing
except the audit files `Audit.lean` and `HeadlineAudit.lean`. It holds the four rate notes, which refine the `O(1/d)`
error term of `Main.main_clean` (Theorem 1 of `ExactEntropy`) to the exact `1/d²` coefficient and to a second-order
remainder, and the two concentration bounds that need the second-order mean.

* `EntropyRates/Proof.lean`: `theorem3`, `theorem3'`, `theorem4`, the proofs of the propositions `Theorem3`, `Theorem3'`,
  `Theorem4` stated in `ExactEntropy/Statement.lean` (namespace `ExactEntropyStatement`, shared with `ExactEntropy`).
* `EntropyRates/ConcProof.lean`, `EntropyRates/ConcProof2.lean`: `theoremConc` and `theoremConc2`, the Chebyshev bounds of
  `ExactEntropy/ConcStatement.lean` and `ConcStatement2.lean`; their mean offset `mean_offset_le` is `theorem4`.
* `Rate/` (rate note 1), `Rate2/` (the exact `1/d²` coefficient `g(τ)`), `Rate3/` (first order in `q, ε²`; `Main.main_eps2`,
  `Main.main_eps2_envelope`, `Main.fluct_eps2`), `Rate4/` (all `τ` at second order; `Main.main_eps4`,
  `Main.main_eps4_envelope`), `Final/` (closed-form profiles `φ`, `g` and the final forms for all `τ`),
  `Tools/DiagMomentClosedForms`.

The statements of `Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc` and `TheoremConc2` are in `ExactEntropy`'s Statement
files; to audit them run `#print axioms ExactEntropyStatement.theorem3` (and so on) after `import EntropyRates`.
-/
