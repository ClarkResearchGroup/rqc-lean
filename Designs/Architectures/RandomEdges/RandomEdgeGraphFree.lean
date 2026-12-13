import Architectures.RandomEdges.RandomEdgeGraphStatement
import Architectures.RandomEdges.RandomEdgeExp.AnyGraph

/-!
# Strong `k`-designs from random edges of any connected graph: the Statement-file theorems

Proofs of the three propositions of `StrongKDesign/RandomEdgeGraphStatement.lean`. They are the results of
`StrongKDesign/RandomEdgeExp/AnyGraph.lean` at the lower bound `Δ = pathGap q k` on the path gap, which is
admissible by `pathGapGe_pathGap` (`StrongKDesign/Middle/PathGapSanity.lean`) and positive by hypothesis.

## Main results

* `randomEdgeGraphKLift : RandomEdgeGraphKLift` (a `k = 2` seed lifts to strong `k`-error);
* `randomEdgeGraphKGapCut : RandomEdgeGraphKGapCut` (any connected graph, sparsest-cut seed);
* `randomEdgeGraphKGapDeg : RandomEdgeGraphKGapDeg` (any connected graph of maximum degree `d < q² + 1`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Lifting a `k = 2` seed on any connected graph, path-gap form.** -/
theorem randomEdgeGraphKLift : RandomEdgeGraphKLift := by
  intro _ q k _ _ _ _ _ hn hq hk hε0 hε1 hΔ hconn hL hP hT
  exact randomEdgeGraphK_lift hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hL hP hT

/-- **Strong `k`-designs from random edges of any connected graph, sparsest-cut form, path-gap form.** -/
theorem randomEdgeGraphKGapCut : RandomEdgeGraphKGapCut := by
  intro _ q k _ _ _ _ _ hn hq hk hc hε0 hε1 hΔ hconn hcut hT
  exact randomEdgeGraphK_cut hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hc hcut hT

/-- **Strong `k`-designs from random edges of a bounded-degree connected graph, path-gap form.** -/
theorem randomEdgeGraphKGapDeg : RandomEdgeGraphKGapDeg := by
  intro _ q k _ _ _ _ _ _ hn hq hk hl1 hl2 hl3 hε0 hε1 hΔ hconn hdeg hT
  exact randomEdgeGraphK_deg hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hdeg hl1 hl2 hl3 hT

end StrongKDesign

end
