import StrongKDesign.Hyp
import StrongKDesign.MiddleArbConstStatement
import StrongKDesign.Middle.PathGap

/-!
# Weak additive-error `k`-designs: the error notion

Plan `Notes/plans/WEAK_K_DESIGN_PLAN.md`, milestone M0. This file imports only Mathlib (through
`StrongKDesign/Hyp.lean`, `StrongKDesign/MiddleArbConstStatement.lean`, `StrongKDesign/Middle/PathGap.lean` and the
Statement files they import). The imports of `MiddleArbConstStatement.lean` and `Middle/PathGap.lean` are kept for
the Statement files that build on this one (`arbPsweep`, `arbK4`, `pathGap`).

A weak `k`-design is about the forward moments only: for every `p ≤ k`, the `p`-fold channel
`X ↦ E[U^{⊗p} X U^{†⊗p}]` of the ensemble is within `ε` of the Haar one in half diamond norm, with an arbitrary
reference system (`WeakErrLe`, the sectors `(p, 0)` of `ParErrLe`). It allows no adaptivity, no inverse and no
conjugate queries; those are the strong errors `SErrLe` and `AFwdLe`.

The weak-design statements are in `Architectures/Brickwork/WeakLogStatement.lean`, `StrongKDesign/WeakLogRouteStatement.lean`,
`StrongKDesign/WeakRandomEdgeStatement.lean` and `StrongKDesign/WeakLowerStatement.lean`. The earlier statements
with `O(log²(n/ε))` sweeps (`WeakGSweepGap`, `WeakBrickworkSweepsGap`) are in `Misc/StrongKDesign/WeakStatement.lean`.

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
