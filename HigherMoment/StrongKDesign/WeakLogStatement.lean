import StrongKDesign.WeakStatement
import StrongKDesign.WeakRandomEdgeStatement

/-!
# Weak additive-error `k`-designs from `g`-sweeps and from brickwork in depth `O(log(n/ε))`: statements

This file imports only Mathlib (through `StrongKDesign/WeakStatement.lean`,
`StrongKDesign/WeakRandomEdgeStatement.lean` and the Statement files they import). The proofs are in
`StrongKDesign/WeakLogProof.lean`.

The two statements are those of `StrongKDesign/WeakStatement.lean` (`WeakGSweepGap`, `WeakBrickworkSweepsGap`) with
smaller sweep counts for large systems. The counts of `WeakStatement.lean` are `arbNord` and `midNord`, a rate of
order `ℓ` times `Λ` with tile length `ℓ` and `Λ` both of order `log(n/ε)`: `O(log²(n/ε))` sweeps for fixed `q`, `k`,
`g`, `Δ`. The counts here are a rate that does not depend on `n` or `ε` times one logarithm:
`O(log(n/ε))` sweeps for fixed `q`, `k`, `g` (or `D`), `Δ`. The rate here is larger than the rate of
`WeakStatement.lean` until the tile length `ℓ = ⌈log_q (64 k² n / tmin)⌉₊` of that file exceeds about `30 w₀`
(brickwork) or `45 w₀` (`g`-sweeps), with `w₀ ≥ 5` defined below, that is for `n/ε²` of order `q^{30 w₀}` resp.
`q^{45 w₀}` or more (at `q = 2`, `k = 3`, `Δ = 0.1`, `ε = 0.01`: from `n ≈ 10^109` resp. `n ≈ 10^167`). For smaller
systems the counts of `WeakStatement.lean` are the smaller ones; both theorems hold, so the minimum of the two counts
is always available.

With `Δ = pathGap q k`, `w₀ = max 5 ⌈log_q (896 k²)⌉`, `C_path = randEdgeCpath q k Δ = ((256 k w₀ log q + 8)/Δ + 4)
e^{33/32}`, `arbK4 q k Δ = (2 log 4 + 16 k log q)/Δ + 4`, and the sweep constants
`arbPsweep q k g = 4 (5 + (104/5) k log q) g²`, `midPsweep D q k = 4 (5 + (104/5) k log q) (4D − 2)²`:

* `weakLogNarb = ⌈(1 + 3 arbK4 · C_path · arbPsweep) log(k n log q / ε²)⌉₊`; the rate has the leading term
  `3 · 16 · 256 · (416/5) e^{33/32} · k³ w₀ (log q)³ g² / Δ²`;
* `weakLogNmid = ⌈(1 + C_path · midPsweep) log(k L^D log q / ε²)⌉₊`; the rate has the leading term
  `256 · (416/5) e^{33/32} · k² w₀ (log q)² (4D − 2)² / Δ`.

Since `w₀ log q ≤ max (5 log q) (log (896 k²) + log q)`, the rates are polynomial in `k` and `log q` (and in `g`
or `D`, `1/Δ`). Both statements assume `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`), which is not proved in
Lean.

## Main definitions

* `weakLogNarb n q k g Δ ε`, `weakLogNmid L D q k Δ ε`: the sweep counts.

## Main statements

* `WeakGSweepLogGap`: a schedule on `n ≥ 2` sites with `weakLogNarb n q k g (pathGap q k) ε` disjoint windows that
  are `g`-sweeps is a weak `k`-design with error `ε`.
* `WeakBrickworkSweepsLogGap`: brickwork on the box `{0, …, L−1}^D` with
  `s ≥ weakLogNmid L D q k (pathGap q k) ε` sweeps in a brick order is a weak `k`-design with error `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Windows for weak `k`-designs from `g`-sweeps: `⌈(1 + randTreeC · arbPsweep) log(k n log q / ε²)⌉₊`, with
`randTreeC q k Δ = 3 arbK4 q k Δ · randEdgeCpath q k Δ` (`StrongKDesign/WeakRandomEdgeStatement.lean`) and
`arbPsweep q k g = 4 (5 + (104/5) k log q) g²`. -/
def weakLogNarb (n q k g : ℕ) (Δ ε : ℝ) : ℕ :=
  ⌈(1 + randTreeC q k Δ * arbPsweep q k g) * Real.log ((k : ℝ) * n * Real.log q / ε ^ 2)⌉₊

/-- Sweeps for weak `k`-designs from `D`-dimensional brickwork:
`⌈(1 + randEdgeCpath · midPsweep) log(k L^D log q / ε²)⌉₊`, with `randEdgeCpath q k Δ`
(`StrongKDesign/WeakRandomEdgeStatement.lean`) and `midPsweep D q k = 4 (5 + (104/5) k log q) (4D − 2)²`. -/
def weakLogNmid (L D q k : ℕ) (Δ ε : ℝ) : ℕ :=
  ⌈(1 + randEdgeCpath q k Δ * midPsweep D q k) * Real.log ((k : ℝ) * (L : ℝ) ^ D * Real.log q / ε ^ 2)⌉₊

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows.** If `0 < pathGap q k`, every schedule on `n ≥ 2`
sites with `weakLogNarb n q k g (pathGap q k) ε` disjoint windows that are `g`-sweeps has weak `k`-error at most
`ε`, for `0 < ε ≤ 1/2`. -/
def WeakGSweepLogGap : Prop :=
  ∀ (n q k g M : ℕ) (S : Fin M → Edge n) (ε : ℝ),
    2 ≤ n → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 → 0 < pathGap q k →
    HasWindows S (weakLogNarb n q k g (pathGap q k) ε) (IsGSweep g) →
    WeakErrLe (lawAvg (q := q) S) k ε

/-- **Weak `k`-designs from `D`-dimensional brickwork, `O(log(n/ε))` sweeps.** If `0 < pathGap q k`, brickwork on
the box `{0, …, L−1}^D` of `s ≥ weakLogNmid L D q k (pathGap q k) ε` sweeps (`2Ds` layers) in a brick order has
weak `k`-error at most `ε`, for `0 < ε ≤ 1/2`. -/
def WeakBrickworkSweepsLogGap : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 1 ≤ k → 0 < ε → ε ≤ 1 / 2 → 0 < pathGap q k →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    weakLogNmid L D q k (pathGap q k) ε ≤ s →
    WeakErrLe (lawAvg (q := q) S) k ε

end StrongKDesign
