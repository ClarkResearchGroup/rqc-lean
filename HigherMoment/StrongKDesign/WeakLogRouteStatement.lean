import StrongKDesign.WeakLogStatement

/-!
# Weak additive-error `k`-designs from `g`-sweeps in depth `O(log(n/ε))`, routed comparison: statement

This file imports only Mathlib (through `StrongKDesign/WeakLogStatement.lean` and the Statement files it imports). The
proof is in `StrongKDesign/WeakLogRouteProof.lean`.

The statement is `WeakGSweepLogGap` (`StrongKDesign/WeakLogStatement.lean`) with a smaller window count. There the
rate is `randTreeC · arbPsweep = 3 arbK4 · C_path · arbPsweep`, where `arbK4 q k Δ = (2 log 4 + 16 k log q)/Δ + 4`
compares a virtual pair of a spanning tree with the gates of its tree path through the path gap. Here the virtual
pair is routed along the tree path with swap gates (`StrongKDesign/Middle/RouteSwap.lean`), which is gap-free and
gives the rate `66 · C_path · arbPsweep` (constant `33`, congestion 2), with `C_path = randEdgeCpath q k Δ`.
The leading term of the rate is `66 · 256 · (416/5) e^{33/32} · k² w₀ (log q)² g² / Δ`, one factor `k log q/Δ` less
than for `weakLogNarb`. `weakLogNarbR ≤ weakLogNarb` for `k ≥ 2`, `0 < Δ ≤ 1` (`weakLogNarbR_le_weakLogNarb`).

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

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows, routed count.** If `0 < pathGap q k`, every schedule
on `n ≥ 2` sites with `weakLogNarbR n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error
at most `ε`, for `0 < ε ≤ 1/2`. -/
def WeakGSweepLogGapR : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 → 0 < pathGap q k →
    HasWindows S (weakLogNarbR n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
