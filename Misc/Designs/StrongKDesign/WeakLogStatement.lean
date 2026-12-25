import Misc.Designs.Architectures.Brickwork.WeakLogStatement

/-!
# Weak additive-error `k`-designs from `g`-sweeps in depth `O(log(n/ε))`, tree comparison: statement

Split from `Misc/Designs/Architectures/Brickwork/WeakLogStatement.lean`. This file imports only Mathlib (through
`Misc/Designs/Architectures/Brickwork/WeakLogStatement.lean` and the Statement files it imports). The proof is in
`Misc/Designs/StrongKDesign/WeakLogProof.lean`.

The count `weakLogNarb` has the rate `randTreeC · arbPsweep = 3 arbK4 · C_path · arbPsweep`, where
`arbK4 q k Δ = (2 log 4 + 16 k log q)/Δ + 4` compares a virtual pair of a spanning tree with the gates of its tree
path through the path gap, and `C_path = randEdgeCpath q k Δ`. The leading term of the rate is
`3 · 16 · 256 · (416/5) e^{33/32} · k³ w₀ (log q)³ g² / Δ²` with `w₀ = max 5 ⌈log_q (896 k²)⌉`. The routed statement
`WeakGSweepLogGapR` (`Misc/Designs/StrongKDesign/WeakLogRouteStatement.lean`) has the rate `66 · C_path · arbPsweep`, one factor
`k log q/Δ` less, and `weakLogNarbR ≤ weakLogNarb` for `k ≥ 2`, `0 < Δ ≤ 1`
(`weakLogNarbR_le_weakLogNarb`, `Misc/Designs/StrongKDesign/WeakLogRouteProof.lean`).

## Main definitions

* `weakLogNarb n q k g Δ ε = ⌈(1 + randTreeC · arbPsweep) log(k n log q / ε²)⌉₊`.

## Main statements

* `WeakGSweepLogGap`: a schedule on `n ≥ 2` sites with `weakLogNarb n q k g (pathGap q k) ε` disjoint windows that
  are `g`-sweeps is a weak `k`-design with error `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Windows for weak `k`-designs from `g`-sweeps: `⌈(1 + randTreeC · arbPsweep) log(k n log q / ε²)⌉₊`, with
`randTreeC q k Δ = 3 arbK4 q k Δ · randEdgeCpath q k Δ` (`StrongKDesign/RandomEdge/WeakStatement.lean`) and
`arbPsweep q k g = 4 (5 + (104/5) k log q) g²`. -/
def weakLogNarb (n q k g : ℕ) (Δ ε : ℝ) : ℕ :=
  ⌈(1 + randTreeC q k Δ * arbPsweep q k g) * Real.log ((k : ℝ) * n * Real.log q / ε ^ 2)⌉₊

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows.** Every schedule on `n ≥ 2`
sites with `weakLogNarb n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error at most
`ε`, for `0 < ε ≤ 1/2`. -/
def WeakGSweepLogGap : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 →
    HasWindows S (weakLogNarb n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
