import StrongKDesign.ArbStatement
import StrongKDesign.MiddleArbConstStatement
import StrongKDesign.Middle.PathGap
import StrongDesign.RandomEdgeStatement
import StrongDesign.RandomStrongStatement
import StrongDesign.StrongStatement

/-!
# Strong `k`-designs from all-to-all random circuits: statements

This file imports only Mathlib (through `StrongKDesign/ArbStatement.lean`, `StrongKDesign/MiddleArbConstStatement.lean`,
`StrongKDesign/Middle/PathGap.lean` and the Statement files of `StrongDesign`) and is part of the audit surface. The
proofs are in `StrongKDesign/RandomLayer/Assembly.lean`.

## The theorem in words

Take `n ≥ 2` qudits of local dimension `q ≥ 2` and a circuit of `T` two-qudit gates. Gate `t` acts on a pair of
distinct qudits chosen uniformly at random (an ordered pair, each with probability `1/(n(n − 1))`) and is a
Haar-random unitary on `U(q²)`; all pair choices and all gates are independent. Let `k ≥ 3`, `0 < ε ≤ 1`,
`κ ≥ 136`, and assume that the path gap `Δ = pathGap q k` (`StrongKDesign/Middle/PathGap.lean`) is positive. If
`T ≥ a2aDepth n q k κ ε (Narb n q k (a2aG n) Δ) (etaArb n q k)`, then the circuit unitary is an `ε`-approximate
strong `k`-design: for every adaptive experiment with at most `k` queries (ancilla, channels between the queries,
each query one of `U, Uᵀ, U†, Ū`, a final measurement), the outcome distributions under the circuit and under the
Haar measure differ by at most `ε` in total variation (`SErrLe`, `StrongKDesign/Defs.lean`).

`0 < pathGap q k` is not proved in Lean; it is the same assumption as in the brickwork headline
(`StrongKDesign/BrickworkGapStatement.lean`).

## Depth

The circuit is cut into `k − 1` blocks `L` of `ℓ_L = a2aRL · τ` gates and `k − 2` blocks `M` of `ℓ_M = a2aRM · τ`
gates, interleaved `L M L ⋯ L`, and each block into windows of `τ = a2aTau n = n ⌈log(128 n)⌉` gates. With
`ε' = ε/2`, `θ = kTheta κ ε' k`, `ε_L = kEpsL κ ε' k η = min(κ (ε'/κ)^(2^(k−2)), η θ)` and the failure budget
`p = a2aP k ε = ε/(8k)` per bad event:
* `a2aRL = 2 max(⌈sameTypeCount n q ε_L⌉₊, ⌈log₂(1/p)⌉₊, ⌈randMixedTime n q (2/(n(n − 1))) (ε_L p) / τ⌉₊)`
  windows per `L` block (each `L` block is then a strong 2-design with `m ≤ η θ`, except with probability `3p`);
* `a2aRM = 2 max(N θ, ⌈log₂(1/p)⌉₊)` windows per `M` block (at least `N θ` of them are `g`-sweeps with
  `g = a2aG n = 16 ⌈log(128 n)⌉`, except with probability `p`);
* `a2aDepth = ((k − 1) a2aRL + (k − 2) a2aRM) τ`.

To leading order (read off the definitions, with `a = ⌈log(128 n)⌉`, `Λ ≈ log n + 2^(k−2) log(2κ/ε)` and
`log(1/ε_L) ≈ log n + 2^(k−1) log(2κ/ε)` for `η = etaArb n q k`), the `L` blocks need about
`(k − 1) · 4/log((q+1)²/(4q)) · n a · log(n/ε_L)` gates and the `M` blocks about
`(k − 2) · 2 n a · Narb(θ)` gates, with
`Narb(θ) ≈ (2 + k/2) · 2 · 12 · 16 · 1024 · k² log q · (5 + (104/5) k log q) · a² Λ² / Δ²`.
So `a2aDepth = O(k⁵ log² q · n log³ n · (log n + 2^k log(κ/ε))² / Δ²)`.

## Main definitions

* `unifW n`: the uniform weight `1/(n(n − 1))` on ordered pairs of distinct sites.
* `iidLaw n q T`: the law of the circuit of `T` i.i.d. uniformly random pairs with Haar gates, the mixture
  `∑_S w(S) ν_S` over all schedules `S : Fin T → Edge n` (`schedWeight`, `RandomEdgeStatement.lean`).
* `a2aA`, `a2aTau`, `a2aG`, `a2aP`, `a2aRL`, `a2aRM`, `a2aDepth`: the constants above.

## Main statements

* `AllToAllKDesign`: the theorem with the middle theorem as a hypothesis (`MiddleGSweep n q k (a2aG n) N η`, any
  sweep count `N` and target `η` with `0 < η θ`).
* `AllToAllKDesignGap`: the headline, with `N = Narb n q k (a2aG n) (pathGap q k)`, `η = etaArb n q k`
  (`MiddleArbConstStatement.lean`) and the hypothesis `0 < pathGap q k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The uniform weight on the `n (n − 1)` ordered pairs of distinct sites. -/
def unifW (n : ℕ) : Edge n → ℝ := fun _ => 1 / ((n : ℝ) * (n - 1))

/-- The law of the circuit of `T` gates on i.i.d. uniformly random ordered pairs of distinct sites, with i.i.d.
Haar gates on `U(q²)`: the mixture of the fixed-schedule laws `lawAvg S` with weights `schedWeight (unifW n) S`. -/
def iidLaw (n q T : ℕ) : Avg n q :=
  fun f => ∑ S : Fin T → Edge n, schedWeight (unifW n) S * lawAvg (q := q) S f

/-- `a = ⌈log(128 n)⌉₊`, the window length per site. -/
def a2aA (n : ℕ) : ℕ := ⌈Real.log (128 * n)⌉₊

/-- `τ = n a`, the window length. -/
def a2aTau (n : ℕ) : ℕ := n * a2aA n

/-- `g = 16 a`, the sweep parameter of a window. -/
def a2aG (n : ℕ) : ℕ := 16 * a2aA n

/-- The failure budget `ε/(8k)` of each of the `4k − 5` bad events. -/
def a2aP (k : ℕ) (ε : ℝ) : ℝ := ε / (8 * k)

/-- Windows per `L` block:
`2 max(⌈sameTypeCount n q ε_L⌉₊, ⌈log₂(1/p)⌉₊, ⌈randMixedTime n q (2/(n(n−1))) (ε_L p) / τ⌉₊)`,
with `ε_L = kEpsL κ (ε/2) k η` and `p = a2aP k ε`. -/
def a2aRL (n q k : ℕ) (κ ε : ℝ) (η : ℝ → ℝ) : ℕ :=
  2 * max (max ⌈sameTypeCount n q (kEpsL κ (ε / 2) k η)⌉₊ ⌈Real.logb 2 (1 / a2aP k ε)⌉₊)
    ⌈randMixedTime n q (2 / ((n : ℝ) * (n - 1))) (kEpsL κ (ε / 2) k η * a2aP k ε) / a2aTau n⌉₊

/-- Windows per `M` block: `2 max(N θ, ⌈log₂(1/p)⌉₊)`, with `θ = kTheta κ (ε/2) k` and `p = a2aP k ε`. -/
def a2aRM (k : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) : ℕ :=
  2 * max (N (kTheta κ (ε / 2) k)) ⌈Real.logb 2 (1 / a2aP k ε)⌉₊

/-- The number of gates: `((k − 1) a2aRL + (k − 2) a2aRM) τ`. -/
def a2aDepth (n q k : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ) : ℕ :=
  ((k - 1) * a2aRL n q k κ ε η + (k - 2) * a2aRM k κ ε N) * a2aTau n

/-- **Strong `k`-designs from all-to-all random circuits, given the middle theorem.** If `MiddleGSweep` holds for
`g = a2aG n` with sweep count `N` and target `η`, and `0 < η θ` (`θ = kTheta κ (ε/2) k`), then `T ≥ a2aDepth` gates
on i.i.d. uniformly random pairs with Haar gates give strong `k`-error at most `ε`. -/
def AllToAllKDesign : Prop :=
  ∀ (n q k T : ℕ) (κ ε : ℝ) (N : ℝ → ℕ) (η : ℝ → ℝ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 →
    MiddleGSweep n q k (a2aG n) N η → 0 < η (kTheta κ (ε / 2) k) →
    a2aDepth n q k κ ε N η ≤ T → SErrLe (iidLaw n q T) k ε

/-- **Strong `k`-designs from all-to-all random circuits.** If `0 < pathGap q k`, a circuit of
`T ≥ a2aDepth n q k κ ε (Narb n q k (a2aG n) (pathGap q k)) (etaArb n q k)` gates, each Haar-random on `U(q²)` and
acting on a uniformly random pair of distinct qudits, all independent, has strong `k`-error at most `ε`. -/
def AllToAllKDesignGap : Prop :=
  ∀ (n q k T : ℕ) (κ ε : ℝ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 136 ≤ κ → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    a2aDepth n q k κ ε (Narb n q k (a2aG n) (pathGap q k)) (etaArb n q k) ≤ T →
    SErrLe (iidLaw n q T) k ε

end StrongKDesign
