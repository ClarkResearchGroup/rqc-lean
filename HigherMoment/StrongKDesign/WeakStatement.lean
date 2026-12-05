import StrongKDesign.Hyp
import StrongKDesign.MiddleArbConstStatement
import StrongKDesign.Middle.PathGap

/-!
# Weak additive-error `k`-designs from `g`-sweeps and from brickwork: statements

Plan `Notes/plans/WEAK_K_DESIGN_PLAN.md`, milestone M0. This file imports only Mathlib (through
`StrongKDesign/Hyp.lean`, `StrongKDesign/MiddleArbConstStatement.lean`, `StrongKDesign/Middle/PathGap.lean` and the
Statement files they import). The proofs are in `StrongKDesign/WeakProof.lean`.

A weak `k`-design is about the forward moments only: for every `p ≤ k`, the `p`-fold channel
`X ↦ E[U^{⊗p} X U^{†⊗p}]` of the ensemble is within `ε` of the Haar one in half diamond norm, with an arbitrary
reference system (`WeakErrLe`, the sectors `(p, 0)` of `ParErrLe`). It allows no adaptivity, no inverse and no
conjugate queries; those are the strong errors `SErrLe` and `AFwdLe`.

Both statements assume `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`), which is not proved in Lean. Their
sweep counts are the ordinary-sector counts of the strong middle theorem: `arbNord` for `g`-sweeps and `midNord` for
brickwork, both of order `k ℓ log q (5 + (104/5) k log q) g² Λ / Δ` with `ℓ` and `Λ` of order `log(n/ε)`. So the depth is
`O(log²(n/ε))` in `n` and `ε` (for fixed `q`, `k`, `g`).

## Main definitions

* `WeakErrLe μ k ε`: `½ ‖Φ^{p,0}_μ − E^{p,0}‖_◇ ≤ ε` for every `p ≤ k`.

## Main statements

* `WeakGSweepGap`: a schedule on `n ≥ 2` sites with `arbNord n q k g (pathGap q k) ε` disjoint windows that are
  `g`-sweeps (each window's gates span a connected graph, and each gate shares a site with at most `g` later and
  at most `g` earlier gates of its window; other gates arbitrary) is a weak `k`-design with error `ε`.
* `WeakBrickworkSweepsGap`: brickwork on the box `{0, …, L−1}^D` with `s ≥ midNord L D q k (pathGap q k) ε` sweeps
  (periods of `2D` layers) in a brick order is a weak `k`-design with error `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The weak (forward, parallel) `k`-design error `≤ ε` (half norm): every sector `(p, 0)` with `p ≤ k`, every
reference and every POVM. -/
def WeakErrLe (μ : Avg n q) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ p ≤ k, ParErrLe μ p 0 ε

/-- **Weak `k`-designs from `g`-sweeps.** If `0 < pathGap q k`, every schedule on `n ≥ 2` sites with
`arbNord n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error at most `ε`, for
`0 < ε ≤ 1/2`. -/
def WeakGSweepGap : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 → 0 < pathGap q k →
    HasWindows S (arbNord n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

/-- **Weak `k`-designs from `D`-dimensional brickwork, counted in sweeps.** If `0 < pathGap q k`, brickwork on the
box `{0, …, L−1}^D` of `s ≥ midNord L D q k (pathGap q k) ε` sweeps (`2Ds` layers) in a brick order has weak
`k`-error at most `ε`, for `0 < ε ≤ 1/2`. -/
def WeakBrickworkSweepsGap : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 → 0 < pathGap q k →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    midNord L D q k (pathGap q k) ε ≤ s →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
