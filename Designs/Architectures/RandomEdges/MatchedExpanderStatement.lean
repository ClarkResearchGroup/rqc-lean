import Architectures.RandomEdges.MatchedStatement
import StrongKDesign.Graph.ExpanderDefs

/-!
# Matched strong additive reduction from `k` to `2` on expanders and the complete graph: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs
are in `Architectures/RandomEdges/MatchedExpander.lean`.

## The model

As in `RandomEdgeGraphStatement.lean`: `G` is a graph on `n` sites, and each of `T` gates is an independent Haar gate
on `U(q²)` acting on an ordered pair of adjacent sites drawn uniformly (`iidLawW n q (reW G) T`). Errors are strong
additive errors in the half norm (`SErrLe`). The only non-arithmetic assumption is `0 < pathGap q k`.

`G` has maximum degree at most `d` (`MaxDegLe G d`) and edge expansion at least `h` (`EdgeExpansionGe G h`), with
`d ≤ A h`. Both `d` and `h` may grow with `n`; the constant depends on the ratio `A` only. The complete graph has
`d = n − 1`, `h = n/2`, `A = 2`.

## Main statements

* `RandomEdgeMatchedExpander`: if `T₂` gates have strong 2-error at most `1/4`, then for every `0 < θ ≤ 1/4`, every
  `T ≥ meF · log (1/θ) · T₂` has strong `k`-error at most `θ`, with `meF = meF q k (pathGap q k) A`.
* `RandomEdgeMatchedExpanderConst`: the case of constant accuracy, `T ≥ meF · T₂` gives strong `k`-error at most `1/4`.
* `RandomEdgeMatchedExpanderSame`: the first statement with the 2-error taken at the same accuracy `θ`.
* `RandomEdgeMatchedComplete`, `RandomEdgeMatchedCompleteConst`: the first two on the complete graph, `A = 2`.

`meF` does not depend on `n`, `d`, `h`, `G` or `θ`.

## Hypotheses

* `0 < h`: for `h ≤ 0` the expansion hypothesis is empty. Connectedness of `G` is not assumed, because it follows from
  expansion with `h > 0`.
* `3 ≤ k`: the case `k = 2` is monotonicity in `T` and repetition.
* `θ ≤ 1/4`: the lower bounds on `T₂` are proved for 2-error at most `1/4`.

## Constants

`Δ` stands for the lower bound on the path gap. The bounds below are for accuracy `1/4`, with `E` edges.
* `meSeed`: the 2-design seed of the middle takes at most `meSeed (E/h) (log n + 1)` gates.
* `meMid`: seed and middle together take at most `meMid (E/h) (log n + 1)` gates.
* `meF`: `(E/d) (log n + 1) ≤ 202 T₂` (coupon collector and one-site cut) turns this into a multiple of `T₂`. The
  factor `maK k log (1/θ)` counts the repetitions that reach the accuracy the ladder from `2` to `k` needs.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The seed of the middle at accuracy `1/4`: at most `meSeed · (E/h) · (log n + 1)` gates. -/
def meSeed (q k : ℕ) (Δ : ℝ) : ℝ :=
  (((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 + 4 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2) *
    (5 + 2 * maCeta q k Δ) + 1

/-- Seed and middle at accuracy `1/4`: at most `meMid · (E/h) · (log n + 1)` gates. -/
def meMid (q k : ℕ) (Δ : ℝ) : ℝ := meSeed q k Δ + 4 * maB q k Δ

/-- **The factor of the matched reduction on expanders** with maximum degree at most `A` times the expansion. -/
def meF (q k : ℕ) (Δ A : ℝ) : ℝ :=
  2 * (((k : ℝ) - 1) * (15 * 2 ^ k) + ((k : ℝ) - 2) * (606 * A * maK k * meMid q k Δ))

/-- **Matched strong additive reduction on expanders, every accuracy `θ ≤ 1/4`.** If `T₂` uniformly random edges of
`G` give strong 2-error at most `1/4`, then every `T ≥ meF · log (1/θ) · T₂` gives strong `k`-error at most `θ`. -/
def RandomEdgeMatchedExpander : Prop :=
  ∀ (n q k d : ℕ) (h A θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h →
    0 < θ → θ ≤ 1 / 4 → SErrLe (iidLawW n q (reW G) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) A * Real.log (1 / θ) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched strong additive reduction on expanders, constant accuracy.** If `T₂` uniformly random edges of `G` give
strong 2-error at most `1/4`, then every `T ≥ meF · T₂` gives strong `k`-error at most `1/4`. -/
def RandomEdgeMatchedExpanderConst : Prop :=
  ∀ (n q k d : ℕ) (h A : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h →
    SErrLe (iidLawW n q (reW G) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) A * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k (1 / 4)

/-- **The same accuracy `θ ≤ 1/4` on both sides**: if `T₂` gates have strong 2-error at most `θ`, then every
`T ≥ meF · log (1/θ) · T₂` has strong `k`-error at most `θ`. -/
def RandomEdgeMatchedExpanderSame : Prop :=
  ∀ (n q k d : ℕ) (h A θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k → 0 < h → MaxDegLe G d → EdgeExpansionGe G h → (d : ℝ) ≤ A * h →
    0 < θ → θ ≤ 1 / 4 → SErrLe (iidLawW n q (reW G) T₂) 2 θ →
    meF q k (pathGap q k) A * Real.log (1 / θ) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ

/-- **Matched reduction on the complete graph, every accuracy `θ ≤ 1/4`** (`A = 2`). -/
def RandomEdgeMatchedComplete : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (T₂ T : ℕ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k → 0 < θ → θ ≤ 1 / 4 →
    SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) 2 * Real.log (1 / θ) * T₂ ≤ T →
    SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k θ

/-- **Matched reduction on the complete graph, constant accuracy** (`A = 2`). -/
def RandomEdgeMatchedCompleteConst : Prop :=
  ∀ (n q k : ℕ) (T₂ T : ℕ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < pathGap q k →
    SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T₂) 2 (1 / 4) →
    meF q k (pathGap q k) 2 * T₂ ≤ T → SErrLe (iidLawW n q (reW (⊤ : SimpleGraph (Fin n))) T) k (1 / 4)

end StrongKDesign

end
