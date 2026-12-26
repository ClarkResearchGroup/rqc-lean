import EntropyRates.AllTau.Absorb
import EntropyRates.AllTau.Concentration
import EntropyRates.AllTau.Defs
import EntropyRates.AllTau.Envelope
import EntropyRates.AllTau.Main
import EntropyRates.Coefficient.BrownianClosedForms
import EntropyRates.Coefficient.BrownianExpansions
import EntropyRates.Coefficient.Defs
import EntropyRates.Coefficient.ExpPoly
import EntropyRates.Coefficient.Glue
import EntropyRates.Coefficient.HaarMoments3
import EntropyRates.Coefficient.ThirdOrder
import EntropyRates.Coefficient.ThirdOrderData
import EntropyRates.Coefficient.ThirdOrderIdent
import EntropyRates.Covariance.CovB
import EntropyRates.Covariance.CovComp
import EntropyRates.Covariance.CovCompScalar
import EntropyRates.Covariance.Defs
import EntropyRates.Covariance.Diag4
import EntropyRates.Covariance.ExactCov
import EntropyRates.Covariance.Master1
import EntropyRates.Covariance.PivotMoments
import EntropyRates.Covariance.ZStep
import EntropyRates.Covariance.Zeta4Moment
import EntropyRates.FirstOrderTerm.Boundary
import EntropyRates.FirstOrderTerm.Brackets
import EntropyRates.FirstOrderTerm.Bulk
import EntropyRates.FirstOrderTerm.Comparisons
import EntropyRates.FirstOrderTerm.Defs
import EntropyRates.FirstOrderTerm.Drift
import EntropyRates.FirstOrderTerm.Mean
import EntropyRates.FirstOrderTerm.Regroup
import EntropyRates.FirstOrderTerm.Sums
import EntropyRates.Profiles.PhiG
import EntropyRates.Profiles.PhiGap
import EntropyRates.Proof
import EntropyRates.Tools.DiagMomentClosedForms

/-!
# EntropyRates: the rate notes for the mean entropy of the random walk, concentration included

Umbrella file; imports every module of the library.

`EntropyRates` is the leaf of the project libraries: it imports `RqcLean` and `ExactEntropy` and is imported by nothing
except the audit files `Audit.lean` and `HeadlineAudit.lean`. It refines the `O(1/d)`
error term of `Main.main_clean` (Theorem 1 of `ExactEntropy`) to the exact `1/d²` coefficient and to a second-order
remainder, and the two concentration bounds that need the second-order mean.

* `EntropyRates/Proof.lean` (`theorem4`) and `Misc/EntropyRates/Theorem3Proof.lean` (`theorem3`, `theorem3'`): the
  proofs of the propositions `Theorem3`, `Theorem3'`, `Theorem4` stated in `ExactEntropy/Statement.lean` (namespace
  `ExactEntropyStatement`, shared with `ExactEntropy`).
* `Misc/EntropyRates/ConcProof.lean`, `Misc/EntropyRates/ConcThetaFreeProof.lean`: `theoremConc` and `theoremConc2`, the
  Chebyshev bounds of
  `Misc/ExactEntropy/ConcStatement.lean` and `Misc/ExactEntropy/ConcThetaFreeStatement.lean`; their mean offset
  `mean_offset_le` is `theorem4`.
* `Covariance/` (`Cov(D̂,Z)` exactly and in the Brownian model), `Coefficient/` (the exact `1/d²` coefficient `g(τ)`),
  `FirstOrderTerm/` (`E D̂` and `Cov(D̂,Z)` to first order in `q = |p₃|/p₂` and `ε²`), `AllTau/` (`AllTau.entropy_split`: the mean
  entropy from `E D̂`, `Cov(D̂,Z)`, `Var Z` and the concentration of the entropy; `Main.main_eps4`, `Main.main_eps4_envelope`),
  `Profiles/` (the closed-form profiles `φ`, `g` in `Profiles/PhiG.lean`, their finite-`d` gap in `Profiles/PhiGap.lean`),
  `Tools/DiagMomentClosedForms`.
* `Misc/EntropyRates/FifthPowerRemainder.lean`: the older form `Main.main_eps2` with the remainder `490(1+τ)⁵/d³`.

The statements of `Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc` and `TheoremConc2` are in `ExactEntropy`'s Statement
files; to audit them run `#print axioms ExactEntropyStatement.theorem3` (and so on) after `import EntropyRates`.
-/
