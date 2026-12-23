import Architectures.RandomEdges.RandomEdgeGraphStatement
import StrongKDesign.RandomEdge.AllToAllWitnessStatement

/-!
# Strong `k`-designs from random gates on a star, single logarithm in `n`: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/RandomEdgeGraphStatement.lean`,
`StrongKDesign/AllToAllWitnessStatement.lean` and those they import) and is part of the audit surface. The proofs
are in `StrongKDesign/StarFree.lean`.

## The model

The star `starGraph c` on the `n` sites has centre `c` and the `n − 1` edges `{c, i}`, `i ≠ c`. Each of `T` gates
is an independent Haar gate on `U(q²)` acting on an ordered edge of the star drawn uniformly (`reW (starGraph c)`,
weight `1/(2(n − 1))` on each of the `2(n − 1)` ordered edges), all choices independent: the law
`iidLawW n q (reW (starGraph c)) T`.

## The argument

The middle blocks of the all-to-all single-log theorem (`AllToAllKDesignWitness`) use the gate law only through
the entropy produced by one gate, `g(ρ) = Σ_e w_e D(ρ‖E_e ρ)`. On the star, a gate on a leaf pair `(i, j)` is
compared with the path `i – c – j`: `D(ρ‖E_{ij} ρ) ≤ arbK4 (D(ρ‖E_{ic} ρ) + D(ρ‖E_{cj} ρ))` (Lemma 4.3 on a path
of three sites, every sector). Every star edge lies on the paths of `n − 2` leaf pairs, so the production of a
uniformly random pair is at most `starC = 2 arbK4` times the production of a uniformly random star edge. The
middle blocks therefore work on the star with every per-gate rate multiplied by `starC`. The `k = 2` blocks come
from the sparsest-cut theorem with cut constant `1/(n − 1)²` (`rgT2Cut`), about `n log(n/η)` gates.

## Constants

With `θ = kTheta 136 ε k`, `Λ = arbLam n q k θ` and `η = etaWit n q k θ`:
* `starC q k Δ = 2 arbK4 q k Δ`, independent of `n`;
* `starNord = ⌈(1 + starC · witA) Λ⌉₊`: gates for the ordinary and `Q` sectors, `O(n log(n/θ))`;
* `Nstar = starNord + ⌊k/2⌋ · lvlN (starC · annA0) k θ`: gates of a middle block; the level summand has no
  factor `n`;
* `starT2 n q η = rgT2Cut n q (1/(n − 1)²) η`: gates of a `k = 2` block;
* `starDepth = (k − 1) starT2 + (k − 2) Nstar`.

For fixed `q`, `k`, `ε`, `Δ` the count is `O(n log n)`, as for `witDepth`, with the same large-system hypothesis
`witLarge` and a constant larger by the factor `starC` in the middle blocks.

## Hypotheses

`0 < pathGap q k`, as in `AllToAllKDesignWitness`, and the large-system hypothesis `witLarge n q k θ`. The first holds
for `q ≥ 2`, `k ≥ 1` by `pathGap_pos` (`StrongKDesign/Middle/PathGapPos.lean`); `StarKDesignWitnessPos`
(`Architectures/PathGapFreeStatement.lean`) is the statement without it.

## Main statement

* `StarKDesignWitness`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The star on `Fin n` with centre `c`: `i` and `j` are adjacent iff `i ≠ j` and one of them is `c`. -/
def starGraph {n : ℕ} (c : Fin n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i _ => i = c

instance starGraph_decAdj {n : ℕ} (c : Fin n) : DecidableRel (starGraph c).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (i = c ∨ j = c)))

/-- Comparison constant of the star against the complete graph: `2 arbK4 q k Δ`. -/
def starC (q k : ℕ) (Δ : ℝ) : ℝ := 2 * arbK4 q k Δ

/-- Gates for the ordinary and `Q` sectors on the star: `⌈(1 + starC · witA) Λ⌉₊`. -/
def starNord (n q k : ℕ) (Δ θ : ℝ) : ℕ := ⌈(1 + starC q k Δ * witA n q k Δ θ) * arbLam n q k θ⌉₊

/-- Gates of a middle block on the star: `starNord + ⌊k/2⌋ · lvlN (starC · annA0) k θ`. -/
def Nstar (n q k : ℕ) (Δ θ : ℝ) : ℕ :=
  starNord n q k Δ θ + midJ k * lvlN (starC q k Δ * annA0 n q k Δ θ) k θ

/-- Gates of a `k = 2` block on the star at accuracy `η`: the sparsest-cut count at cut constant `1/(n − 1)²`. -/
def starT2 (n q : ℕ) (η : ℝ) : ℕ := rgT2Cut n q (1 / ((n : ℝ) - 1) ^ 2) η

/-- The number of gates `(k − 1) starT2 + (k − 2) Nstar`, with `θ = kTheta 136 ε k` and accuracy
`etaWit n q k θ` for the `k = 2` blocks. -/
def starDepth (n q k : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * starT2 n q (etaWit n q k (kTheta 136 ε k)) + (k - 2) * Nstar n q k Δ (kTheta 136 ε k)

/-- **Strong `k`-designs from random gates on a star, single logarithm in `n`.** If `0 < pathGap q k` and the
system is large (`witLarge`), a circuit of `T ≥ starDepth n q k (pathGap q k) ε` gates, each Haar-random on
`U(q²)` on a uniformly random ordered edge of the star with centre `c`, all independent, has strong `k`-error at
most `ε`. -/
def StarKDesignWitness : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (c : Fin n), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    witLarge n q k (kTheta 136 ε k) → starDepth n q k (pathGap q k) ε ≤ T →
      SErrLe (iidLawW n q (reW (starGraph c)) T) k ε

end StrongKDesign

end
