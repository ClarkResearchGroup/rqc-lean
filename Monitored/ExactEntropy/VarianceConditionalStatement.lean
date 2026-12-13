import ExactEntropy.Statement

/-!
# The variance of the walk entropy (self-contained)

This file imports **only** `ExactEntropy/Statement.lean` (which imports only Mathlib) and uses its
conventions: `pathMeasure` and the walk entropy `S B t`. It defines `VarS B t`, the variance of `S_t` under the
path measure, which the proof of the log-free variance bound (`ExactEntropy/VarianceLogFreeProof.lean`) and the
bridge `VarS_eq` (`ExactEntropy/Bridge.lean`) use.

The variance bounds `TheoremVar1` and `TheoremVar2`, conditional on a Poincaré inequality `PoincareU' d` on `U(d)`,
are stated in `Misc/ExactEntropy/VarianceConditionalStatement.lean` (outside the main line): the log-free bound
`TheoremVar3Final` (`ExactEntropy/VarianceLogFreeStatement.lean`) is asymptotically better.
-/

open Matrix MeasureTheory Real

noncomputable section

namespace ExactEntropyStatement

variable {d : ℕ}

/-- variance of the entropy `S_t` under the path measure -/
def VarS (B : Matrix (Fin d) (Fin d) ℂ) (t : ℕ) : ℝ :=
  ∫ V, (S B t V - ∫ W, S B t W ∂pathMeasure t) ^ 2 ∂pathMeasure t

end ExactEntropyStatement
