import ExactEntropy.Noisy.ProofP
import ExactEntropy.Noisy.ProofIneq
import ExactEntropy.Noisy.ProofN
import ExactEntropy.Noisy.ProofUnit
import ExactEntropy.Noisy.ProofN2
import ExactEntropy.Noisy.ProofNunif
import ExactEntropy.Noisy.ProofNcor
import ExactEntropy.Noisy.ProofNzero

/-!
# Theorems P, P′, N(1), N(2) and Corollary N for random compositions of a CP map: proofs

The statements are in `ExactEntropy/Noisy/Statement.lean` (self-contained; imports only
`ExactEntropy/Statement.lean`, which imports only Mathlib):

* `NoisyStatement.theoremP : TheoremP` (`Noisy/ProofP.lean`): exact second-moment recursion
  `(E (tr X_t)², E tr X_t²) = M^t ((tr X)², tr X²)` and first moment, arbitrary finite Kraus family, arbitrary start;
* `NoisyStatement.theoremPineq : TheoremPineq` (`Noisy/ProofIneq.lean`): `p ≤ 1`, and for the excess-purity ratio
  `y_t`: `y_t ≥ 0`, `y_{t+1} = (v* + p̂ y_t)/(1 + ε y_t)`, `y_{t+1} ≤ v* + p y_t`, `y_t ≤ v* ∑_{j<t} p^j + p^t y_0`;
* `NoisyStatement.theoremN1 : TheoremN1` and `NoisyStatement.theoremN1explicit : TheoremN1explicit`
  (`Noisy/ProofN.lean`): the noise-floor tail bound for the chain started at `1`, on the product Haar path space;
* `NoisyStatement.theoremN1start : TheoremN1start`, `NoisyStatement.theoremN1startExplicit : TheoremN1startExplicit`
  (`Noisy/ProofN2.lean`): N(1) for an arbitrary deterministic start `Y ⪰ 0`, `tr Y > 0`, recursion from `(1, y₀(Y))`;
* `NoisyStatement.theoremN2 : TheoremN2` (`Noisy/ProofNunif.lean`): the bound uniform in `t` (restart at `t − k`,
  splitting `pathMeasure (m+k)` as `pathMeasure m ⊗ pathMeasure k`);
* `NoisyStatement.corollaryN : CorollaryN` (`Noisy/ProofNcor.lean`): noise-dominated regime,
  `sup_t P(tr X_t > 0, log d − S_t ≥ x) → 0`;
* `NoisyStatement.chainNonzero : ChainNonzero`, `NoisyStatement.theoremN2' : TheoremN2'`,
  `NoisyStatement.corollaryN' : CorollaryN'` (`Noisy/ProofNzero.lean`): `P(X_t = 0) = 0`, hence N(2) and the
  corollary for the plain events (no restriction to `{tr X_t > 0}`).

`NoisyStatement.Ex_trace_sq_of_P` (`Noisy/ProofUnit.lean`) rederives `HaarTwirl.Ex_trace_sq` (one Kraus operator)
from Theorem P.
-/

#print axioms NoisyStatement.theoremP
#print axioms NoisyStatement.theoremPineq
#print axioms NoisyStatement.theoremN1
#print axioms NoisyStatement.theoremN1explicit
#print axioms NoisyStatement.Ex_trace_sq_of_P
#print axioms NoisyStatement.theoremN1start
#print axioms NoisyStatement.theoremN1startExplicit
#print axioms NoisyStatement.theoremN2
#print axioms NoisyStatement.corollaryN
#print axioms NoisyStatement.chainNonzero
#print axioms NoisyStatement.theoremN2'
#print axioms NoisyStatement.corollaryN'
