import Designs.Model.WeakStatement
import Misc.Designs.StrongKDesign.MiddleConstStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Weak additive-error `k`-designs from `g`-sweeps and from brickwork in `O(log²(n/ε))` sweeps: statements

Split from `Designs/Model/WeakStatement.lean`, which keeps the error notion `WeakErrLe`. This file imports only
Mathlib (through `Designs/Model/WeakStatement.lean` and the Statement files it imports). The proofs are in
`Misc/Designs/StrongKDesign/WeakProof.lean`. The single-log statements `WeakGSweepLogGapR`
(`Misc/Designs/StrongKDesign/WeakLogRouteStatement.lean`) and `WeakBrickworkSweepsLogGap`
(`Misc/Designs/Architectures/Brickwork/WeakLogStatement.lean`)
are asymptotically better.

Neither statement has a hypothesis on the path gap, which is positive for `q ≥ 2`, `k ≥ 1` (`pathGap_pos`,
`Misc/Designs/StrongKDesign/Middle/PathGapPos.lean`). Their
sweep counts are the ordinary-sector counts of the strong middle theorem: `arbNord` for `g`-sweeps and `midNord` for
brickwork, both of order `k ℓ log q (5 + (104/5) k log q) g² Λ / Δ` with `ℓ` and `Λ` of order `log(n/ε)`. So the depth is
`O(log²(n/ε))` in `n` and `ε` (for fixed `q`, `k`, `g`).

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

/-- **Weak `k`-designs from `g`-sweeps.** Every schedule on `n ≥ 2` sites with
`arbNord n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error at most `ε`, for
`0 < ε ≤ 1/2`. -/
def WeakGSweepGap : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
    HasWindows S (arbNord n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

/-- **Weak `k`-designs from `D`-dimensional brickwork, counted in sweeps.** Brickwork on the
box `{0, …, L−1}^D` of `s ≥ midNord L D q k (pathGap q k) ε` sweeps (`2Ds` layers) in a brick order has weak
`k`-error at most `ε`, for `0 < ε ≤ 1/2`. -/
def WeakBrickworkSweepsGap : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    midNord L D q k (pathGap q k) ε ≤ s →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
