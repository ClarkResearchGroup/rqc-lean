import Designs.Model.MiddleStatement
import Designs.Constants.AnyGraphStatement
import Designs.Model.PathGapStatement

/-!
# Weak `k`-designs: error for parallel queries

`WeakErrLe μ k ε`: for every `p ≤ k`, the channel `X ↦ E[U^{⊗p} X U^{†⊗p}]` of the ensemble is within `ε` of the Haar
one in half the diamond norm (the sectors `(p, 0)` of `ParErrLe`). It covers experiments that make all queries to `U`
in parallel. The definition of a weak design in the theorems, `ApproxDesign.IsWeakDesign`
(`Results/Definitions/DesignVariants.lean`), also allows adaptive experiments and is stronger.

This file imports only Mathlib, through Statement files. Its imports of `Designs/Constants/AnyGraphStatement.lean` and
`Designs/Model/PathGapStatement.lean` are kept for the Statement files that build on this one.

The theorems on weak designs are in `Results/Weak/Relative/` (upper bounds) and `Results/LowerBounds/GateCount.lean`.
Additive statements with explicit constants are in `Misc/Designs/StrongKDesign/Weak*Statement.lean` and
`Misc/Designs/Architectures/Brickwork/WeakLogStatement.lean`.

## Main definitions

* `WeakErrLe μ k ε`: `½ ‖Φ^{p,0}_μ − E^{p,0}‖_◇ ≤ ε` for every `p ≤ k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The weak (forward, parallel) `k`-design error `≤ ε` (half norm): every sector `(p, 0)` with `p ≤ k`, every
reference and every POVM. -/
def WeakErrLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p ≤ k, ParErrLe μ p 0 ε

end StrongKDesign
