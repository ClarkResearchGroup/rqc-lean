import Noisy.ExactMomentsProof
import Noisy.PurityBoundProof
import Noisy.NoiseFloorProof
import Noisy.SingleKrausProof
import Noisy.NoiseFloorStartProof
import Noisy.NoiseFloorUniformProof
import Noisy.NoiseDominatedProof
import Noisy.ChainNonzeroProof

/-!
# Theorems P, P′, N(1), N(2) and Corollary N for random compositions of a CP map: proofs

The statements are in `Noisy/Statement.lean` (self-contained; imports only
`ExactEntropy/Statement.lean`, which imports only Mathlib):

* `NoisyStatement.theoremP : TheoremP` (`Noisy/ExactMomentsProof.lean`): exact second-moment recursion
  `(E (tr X_t)², E tr X_t²) = M^t ((tr X)², tr X²)` and first moment, arbitrary finite Kraus family, arbitrary start;
* `NoisyStatement.theoremPineq : TheoremPineq` (`Noisy/PurityBoundProof.lean`): `p ≤ 1`, and for the excess-purity ratio
  `y_t`: `y_t ≥ 0`, `y_{t+1} = (v* + p̂ y_t)/(1 + ε y_t)`, `y_{t+1} ≤ v* + p y_t`, `y_t ≤ v* ∑_{j<t} p^j + p^t y_0`;
* `NoisyStatement.theoremN1 : TheoremN1` and `NoisyStatement.theoremN1explicit : TheoremN1explicit`
  (`Noisy/NoiseFloorProof.lean`): the noise-floor tail bound for the chain started at `1`, on the product Haar path space;
* `NoisyStatement.theoremN1start : TheoremN1start`, `NoisyStatement.theoremN1startExplicit : TheoremN1startExplicit`
  (`Noisy/NoiseFloorStartProof.lean`): N(1) for an arbitrary deterministic start `Y ⪰ 0`, `tr Y > 0`, recursion from `(1, y₀(Y))`;
* `NoisyStatement.theoremN2 : TheoremN2` (`Noisy/NoiseFloorUniformProof.lean`): the bound uniform in `t` (restart at `t − k`,
  splitting `pathMeasure (m+k)` as `pathMeasure m ⊗ pathMeasure k`);
* `NoisyStatement.corollaryN : CorollaryN` (`Noisy/NoiseDominatedProof.lean`): noise-dominated regime,
  `sup_t P(tr X_t > 0, log d − S_t ≥ x) → 0`;
* `NoisyStatement.chainNonzero : ChainNonzero`, `NoisyStatement.theoremN2' : TheoremN2'`,
  `NoisyStatement.corollaryN' : CorollaryN'` (`Noisy/ChainNonzeroProof.lean`): `P(X_t = 0) = 0`, hence N(2) and the
  corollary for the plain events (no restriction to `{tr X_t > 0}`).

`NoisyStatement.Ex_trace_sq_of_P` (`Noisy/SingleKrausProof.lean`) rederives the core formula `Rqc.HaarStep.Ex_trace_sq`
(`RqcLean/Channel/HaarStep.lean`, one Kraus operator) from Theorem P.
-/
