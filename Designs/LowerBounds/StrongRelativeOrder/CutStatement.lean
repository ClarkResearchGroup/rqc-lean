import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.RelativeErrorStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Results.LowerBounds.RelativeError

/-!
# Strong relative error, random edges: the bound from a cut, for one sector

This file imports only Mathlib (through the Statement files it imports). The proofs are in
`CutProof.lean`.

As in `Statement.lean`, only the upper half of the relative error is assumed, for `k` copies of `U`
and `k` copies of `Ū` (`SecRelUpper _ k k C`). `A` is a nonempty set of `a` sites.
`StrongRelIidOrder` and `StrongRelRandomEdgeOrder` (`Statement.lean`) are the versions for one site
`v`, with `2 (n − 1)` in place of `2 (n − a) − 1`.

## Main statements

* `StrongRelIidCutOrder`: independent random edges, in terms of the probability `cutW w A` that a
  gate crosses the cut.
* `StrongRelGraphCutOrder`: uniformly random edges of a graph, in terms of the number `cutEdges G A`
  of edges between `A` and its complement.

There is no condition on `k`. The bounds say something for `4k < q^(2(n − a) − 1)`. The statement
for designs, in terms of the smallest cut of the graph, is `StrongRelMinCutOrder`
(`Results/LowerBounds/StrongRelativeOrder.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Independent random edges.** Let `T` gates act on independent edges with law `w`, let `A` be a
nonempty set of `a` sites, and let `c = cutW w A` be the probability that a gate acts on one site in
`A` and one outside. If the channel of `k` copies of `U` and `k` of `Ū` is at most `C` times that of
Haar, then `(1 − c) (k ((2 (n − a) − 1) log q − log (4k)) − log C) ≤ c T`. -/
def StrongRelIidCutOrder : Prop :=
  ∀ (n q k T : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (C : ℝ),
    2 ≤ q → A.Nonempty → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
      SecRelUpper (iidLawW n q w T) k k C →
      (1 - cutW w A) *
          (k * ((2 * ((n : ℝ) - A.card) - 1) * Real.log q - Real.log (4 * k)) - Real.log C) ≤
        cutW w A * T

/-- **Random edges of a graph.** The same for `T` uniformly random edges of a graph `G` with
`E = reE G ≥ 1` edges, `m = cutEdges G A` of them between `A` and its complement:
`(E − m) (k ((2 (n − a) − 1) log q − log (4k)) − log C) ≤ m T`. -/
def StrongRelGraphCutOrder : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) (C : ℝ),
    2 ≤ q → A.Nonempty → 1 ≤ reE G → SecRelUpper (iidLawW n q (reW G) T) k k C →
      ((reE G : ℝ) - cutEdges G A) *
          (k * ((2 * ((n : ℝ) - A.card) - 1) * Real.log q - Real.log (4 * k)) - Real.log C) ≤
        cutEdges G A * T

end StrongKDesign

end
