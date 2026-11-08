import EntropyRates.AllTau.Absorb
import EntropyRates.AllTau.Cubic
import EntropyRates.AllTau.Defs
import EntropyRates.AllTau.Envelope
import EntropyRates.AllTau.Holder
import EntropyRates.AllTau.LogZ
import EntropyRates.AllTau.LogZStep
import EntropyRates.AllTau.Main
import EntropyRates.AllTau.Pointwise
import EntropyRates.AllTau.Renyi
import EntropyRates.AllTau.XiBound
import EntropyRates.Coefficient.BrownianClosedForms
import EntropyRates.Coefficient.BrownianComparison
import EntropyRates.Coefficient.BrownianComparisonBulk
import EntropyRates.Coefficient.BrownianExpansions
import EntropyRates.Coefficient.Bulk
import EntropyRates.Coefficient.BulkLabels
import EntropyRates.Coefficient.Decomposition
import EntropyRates.Coefficient.Defs
import EntropyRates.Coefficient.Deriv3
import EntropyRates.Coefficient.Deriv3Haar
import EntropyRates.Coefficient.Deriv3Scalar
import EntropyRates.Coefficient.ExactT2
import EntropyRates.Coefficient.ExpPoly
import EntropyRates.Coefficient.Glue
import EntropyRates.Coefficient.HaarMoments3
import EntropyRates.Coefficient.Master2
import EntropyRates.Coefficient.ThirdOrder
import EntropyRates.Coefficient.ThirdOrderData
import EntropyRates.Coefficient.ThirdOrderIdent
import EntropyRates.Coefficient.Weights2
import EntropyRates.ConcProof
import EntropyRates.ConcThetaFreeProof
import EntropyRates.Covariance.CovB
import EntropyRates.Covariance.CovComp
import EntropyRates.Covariance.CovCompScalar
import EntropyRates.Covariance.Defs
import EntropyRates.Covariance.Diag4
import EntropyRates.Covariance.ExactCov
import EntropyRates.Covariance.KBound
import EntropyRates.Covariance.LogRatioBound
import EntropyRates.Covariance.Master1
import EntropyRates.Covariance.PivotMoments
import EntropyRates.Covariance.ZStep
import EntropyRates.Covariance.Zeta4Moment
import EntropyRates.FirstOrderTerm.Boundary
import EntropyRates.FirstOrderTerm.BoundaryG
import EntropyRates.FirstOrderTerm.BoundaryGAux
import EntropyRates.FirstOrderTerm.Brackets
import EntropyRates.FirstOrderTerm.Bulk
import EntropyRates.FirstOrderTerm.BulkInst
import EntropyRates.FirstOrderTerm.BulkInstScalar
import EntropyRates.FirstOrderTerm.Comparisons
import EntropyRates.FirstOrderTerm.Defs
import EntropyRates.FirstOrderTerm.Drift
import EntropyRates.FirstOrderTerm.Main
import EntropyRates.FirstOrderTerm.Mean
import EntropyRates.FirstOrderTerm.Regroup
import EntropyRates.FirstOrderTerm.Sums
import EntropyRates.FirstOrderTerm.Theta
import EntropyRates.Profiles.Main
import EntropyRates.Profiles.PhiG
import EntropyRates.Profiles.PhiGap
import EntropyRates.Proof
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
* `EntropyRates/ConcProof.lean`, `EntropyRates/ConcThetaFreeProof.lean`: `theoremConc` and `theoremConc2`, the Chebyshev bounds of
  `ExactEntropy/ConcStatement.lean` and `ExactEntropy/ConcThetaFreeStatement.lean`; their mean offset `mean_offset_le` is `theorem4`.
* `Covariance/` (rate note 1; the bound `K(τ)` is `Covariance/KBound.lean`), `Coefficient/` (rate note 2: the exact `1/d²`
  coefficient `g(τ)`; its glue lemmas are `Coefficient/Glue.lean`), `FirstOrderTerm/` (rate note 3: first order in `q, ε²`; `Main.main_eps2`,
  `Main.main_eps2_envelope`, `Main.fluct_eps2`), `AllTau/` (rate note 4: all `τ` at second order; `Main.main_eps4`,
  `Main.main_eps4_envelope`), `Profiles/` (the closed-form profiles `φ`, `g` in `Profiles/PhiG.lean`, their finite-`d` gap in
  `Profiles/PhiGap.lean`, and the final forms for all `τ` in `Profiles/Main.lean`), `Tools/DiagMomentClosedForms`.

The statements of `Theorem3`, `Theorem3'`, `Theorem4`, `TheoremConc` and `TheoremConc2` are in `ExactEntropy`'s Statement
files; to audit them run `#print axioms ExactEntropyStatement.theorem3` (and so on) after `import EntropyRates`.
-/
