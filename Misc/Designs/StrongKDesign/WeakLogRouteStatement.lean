import Designs.Model.WeakStatement
import Designs.Model.RandomEdgeStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Weak additive-error `k`-designs from `g`-sweeps in depth `O(log(n/ε))`, routed comparison: statement

This file imports only Mathlib (through `Designs/Model/WeakStatement.lean`,
`Designs/Model/RandomEdgeStatement.lean` and the Statement files they import). The proof is in
`Misc/Designs/StrongKDesign/WeakLogRouteProof.lean`.
`RelKDesignWeak` (`Misc/Designs/StrongKDesign/RelDesignStatement.lean`) needs
`C(q) (k min(L, n) + L log n + log(1/ε))` windows, `L = log(2k)`, for every overlap `g`, while the count here grows like
`g²`.

The per-window bound compares a virtual pair of a spanning tree of each window with the gates of the window. The
virtual pair is routed along the tree path with swap gates
(`Designs/Strong/Additive/HigherMoments/Criteria/SwapRouting.lean`), which is gap-free and gives the rate
`66 · C_path · arbPsweep` (constant `33`, congestion 2), with `C_path = randEdgeCpath q k Δ` and
`arbPsweep q k g = 4 (5 + (104/5) k log q) g²`. The leading term of the rate is
`66 · 256 · (416/5) e^{33/32} · k² w₀ (log q)² g² / Δ`, with `w₀ = max 5 ⌈log_q (896 k²)⌉`. The earlier statement
`WeakGSweepLogGap` (`Misc/Designs/StrongKDesign/WeakLogStatement.lean`) compares through the path gap instead, with rate
`3 arbK4 · C_path · arbPsweep`, one factor `k log q/Δ` more.

## Main definitions

* `weakLogNarbR n q k g Δ ε = ⌈(1 + 66 · C_path · arbPsweep) log(k n log q / ε²)⌉₊`.

## Main statements

* `WeakGSweepLogGapR`: a schedule on `n ≥ 2` sites with `weakLogNarbR n q k g (pathGap q k) ε` disjoint windows that
  are `g`-sweeps is a weak `k`-design with error `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Windows for weak `k`-designs from `g`-sweeps, routed: `⌈(1 + 66 · randEdgeCpath · arbPsweep) log(k n log q / ε²)⌉₊`. -/
def weakLogNarbR (n q k g : ℕ) (Δ ε : ℝ) : ℕ :=
  ⌈(1 + 66 * randEdgeCpath q k Δ * arbPsweep q k g) * Real.log ((k : ℝ) * n * Real.log q / ε ^ 2)⌉₊

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows, routed count.** Every schedule
on `n ≥ 2` sites with `weakLogNarbR n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error
at most `ε`, for `0 < ε ≤ 1/2`. -/
def WeakGSweepLogGapR : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
    HasWindows S (weakLogNarbR n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
