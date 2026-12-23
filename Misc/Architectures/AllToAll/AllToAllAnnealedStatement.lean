import Misc.StrongKDesign.RandomEdge.AllToAllAnnealedStatement

/-!
# Strong `k`-designs from all-to-all random circuits, annealed constants: statements

This file imports only Mathlib, through `StrongKDesign/AllToAllAnnealedStatement.lean` (`annT2`, `Nann`) and the
Statement files it imports (`StrongKDesign/AllToAllStatement.lean`: `iidLaw`;
`StrongKDesign/MiddleArbConstStatement.lean`: `arbEll`, `arbKblk`, `arbLam`, `etaArb`;
`StrongKDesign/LadderStatement.lean`: `kTheta`; `StrongKDesign/Middle/PathGap.lean`: `pathGap`;
`StrongKDesign/Defs.lean`: `SErrLe`), and is part of the audit surface. The proofs are in
`Misc/Architectures/AllToAll/Annealed/Assembly.lean`.

## The theorem in words

Take `n ≥ 2` qudits of local dimension `q ≥ 2` and a circuit of `T` two-qudit gates. Gate `t` acts on a pair of
distinct qudits chosen uniformly at random (an ordered pair, each with probability `1/(n(n − 1))`) and is a
Haar-random unitary on `U(q²)`; all pair choices and all gates are independent. Let `k ≥ 3`, `0 < ε ≤ 1`, and assume
that the path gap `Δ = pathGap q k` (`StrongKDesign/Middle/PathGap.lean`) is positive. If
`T ≥ annDepth n q k Δ ε`, the circuit unitary is an `ε`-approximate strong `k`-design (`SErrLe`,
`StrongKDesign/Defs.lean`).

`0 < pathGap q k` holds for `q ≥ 2`, `k ≥ 1` by `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`);
`AllToAllKDesignAnnealedPos` (`Architectures/PathGapFreeStatement.lean`) is the statement without this hypothesis.
It is the same hypothesis as in the brickwork headline
(`Architectures/Brickwork/BrickworkGapStatement.lean`) and in `AllToAllKDesignGap` (`Misc/StrongKDesign/AllToAllStatement.lean`).

## Depth

With `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))` and `η = etaArb n q k θ = θ⁴/(64 · 4^k k³ n log q)`, the circuit is
cut into `k − 1` blocks of `T₂ = annT2 n q η` gates (each a strong 2-design with error `η`) and `k − 2` middle
blocks of `N = Nann n q k Δ θ` gates, where, with the brickwork constants at `L = n`, `D = 1`
(`Kblk = arbKblk`, `ℓ = arbEll`, `Λ = arbLam`),
`N = ⌈(1 + 4 Kblk (n − 1)) Λ⌉₊ + ⌊k/2⌋ ⌈(1 + Kblk (2ℓ − 1)) Λ⌉₊`. Surplus gates go into the last 2-design block.
`annT2 n q η = ⌈max(½((3q²+1)/(q²−1))² (n−1)(3 log n + log(1/η)), ((q+1)/(q−1))² n log(35n/η))⌉₊`.
To leading order, `annDepth = O(k² n (log n + 2^k log(1/ε))² / Δ)` gates.

## Main definitions

* `annDepth`: `(k − 1) annT2 + (k − 2) Nann` (the counts `annA`, `annA0`, `annNord`, `annNq`, `Nann`, `annT2` are
  defined in `StrongKDesign/AllToAllAnnealedStatement.lean`).

## Main statement

* `AllToAllKDesignAnnealed`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The number of gates `(k − 1) T₂ + (k − 2) N`, with `θ = kTheta 136 ε k`, `T₂ = annT2 n q (etaArb n q k θ)`,
`N = Nann n q k Δ θ`. -/
def annDepth (n q k : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * annT2 n q (etaArb n q k (kTheta 136 ε k)) + (k - 2) * Nann n q k Δ (kTheta 136 ε k)

/-- **Strong `k`-designs from all-to-all random circuits (annealed constants).** If `0 < pathGap q k`, a circuit
of `T ≥ annDepth n q k (pathGap q k) ε` gates, each Haar-random on `U(q²)` on a uniformly random pair of distinct
qudits, all independent, has strong `k`-error at most `ε`. -/
def AllToAllKDesignAnnealed : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    annDepth n q k (pathGap q k) ε ≤ T → SErrLe (iidLaw n q T) k ε

end StrongKDesign
