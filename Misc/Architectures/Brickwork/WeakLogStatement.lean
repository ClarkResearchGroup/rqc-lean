import StrongKDesign.WeakStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Weak additive-error `k`-designs from brickwork in depth `O(log(n/ε))`: statement

This file imports only Mathlib (through `StrongKDesign/WeakStatement.lean`,
`StrongKDesign/RandomEdge/WeakStatement.lean` and the Statement files they import). The proof is in
`Misc/Architectures/Brickwork/WeakLogProof.lean`. The `g`-sweep statement with one logarithm is `WeakGSweepLogGapR`
(`Misc/StrongKDesign/WeakLogRouteStatement.lean`). `RelKDesignWeak` (`StrongKDesign/RelDesignStatement.lean`) has the
same order in `n` and `ε` for every circuit, with a constant that does not depend on `D`; that constant is existential,
the one here is explicit.

The sweep count here is a rate that does not depend on `n` or `ε` times one logarithm: `O(log(n/ε))` sweeps for
fixed `q`, `k`, `D`, `Δ`. The earlier brickwork statement `WeakBrickworkSweepsGap`
(`Misc/StrongKDesign/WeakStatement.lean`) has the count `midNord`, a rate of order `ℓ` times `Λ` with tile length
`ℓ` and `Λ` both of order `log(n/ε)`: `O(log²(n/ε))` sweeps. The rate here is larger than the rate of `midNord`
until the tile length `ℓ = ⌈log_q (64 k² n / tmin)⌉₊` exceeds about `30 w₀`, with `w₀ ≥ 5` defined below, that is
for `n/ε²` of order `q^{30 w₀}` or more (at `q = 2`, `k = 3`, `Δ = 0.1`, `ε = 0.01`: from `n ≈ 10^109`).

With `Δ = pathGap q k`, `w₀ = max 5 ⌈log_q (896 k²)⌉`, `C_path = randEdgeCpath q k Δ = ((256 k w₀ log q + 8)/Δ + 4)
e^{33/32}` and the sweep constant `midPsweep D q k = 4 (5 + (104/5) k log q) (4D − 2)²`:

* `weakLogNmid = ⌈(1 + C_path · midPsweep) log(k L^D log q / ε²)⌉₊`; the rate has the leading term
  `256 · (416/5) e^{33/32} · k² w₀ (log q)² (4D − 2)² / Δ`.

Since `w₀ log q ≤ max (5 log q) (log (896 k²) + log q)`, the rate is polynomial in `k`, `log q`, `D` and `1/Δ`. The
statement assumes `0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`), which holds for `q ≥ 2`, `k ≥ 1` by
`pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`); `WeakBrickworkSweepsLogGapPos`
(`Misc/Architectures/PathGapFreeStatement.lean`) is the statement without this hypothesis.

## Main definitions

* `weakLogNmid L D q k Δ ε`: the sweep count.

## Main statements

* `WeakBrickworkSweepsLogGap`: brickwork on the box `{0, …, L−1}^D` with
  `s ≥ weakLogNmid L D q k (pathGap q k) ε` sweeps in a brick order is a weak `k`-design with error `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Sweeps for weak `k`-designs from `D`-dimensional brickwork:
`⌈(1 + randEdgeCpath · midPsweep) log(k L^D log q / ε²)⌉₊`, with `randEdgeCpath q k Δ`
(`StrongKDesign/RandomEdge/WeakStatement.lean`) and `midPsweep D q k = 4 (5 + (104/5) k log q) (4D − 2)²`. -/
def weakLogNmid (L D q k : ℕ) (Δ ε : ℝ) : ℕ :=
  ⌈(1 + randEdgeCpath q k Δ * midPsweep D q k) * Real.log ((k : ℝ) * (L : ℝ) ^ D * Real.log q / ε ^ 2)⌉₊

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
