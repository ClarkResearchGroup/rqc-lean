import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.AnyGraph
import Misc.Designs.StrongKDesign.Middle.PathGapPos

/-!
# Strong `k`-designs from random edges of any connected graph: the Statement-file theorems

Proofs of the three propositions of `Misc/Designs/Architectures/RandomEdges/RandomEdgeGraphStatement.lean`. They are the
results of
`Misc/Designs/Architectures/RandomEdges/RandomEdgeExp/AnyGraph.lean` at the lower bound `Δ = pathGap q k` on the path
gap, which is
admissible by `pathGapGe_pathGap` (`Designs/KCopies/Step2GatesToRegion/PathGapBasic.lean`) and positive by
`pathGap_pos`.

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
  intro _ q k _ _ _ _ _ hn hq hk hε0 hε1 hconn hL hP hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact randomEdgeGraphK_lift hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hL hP hT

/-- **Strong `k`-designs from random edges of any connected graph, sparsest-cut form, path-gap form.** -/
theorem randomEdgeGraphKGapCut : RandomEdgeGraphKGapCut := by
  intro _ q k _ _ _ _ _ hn hq hk hc hε0 hε1 hconn hcut hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact randomEdgeGraphK_cut hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hc hcut hT

/-- **Strong `k`-designs from random edges of a bounded-degree connected graph, path-gap form.** -/
theorem randomEdgeGraphKGapDeg : RandomEdgeGraphKGapDeg := by
  intro _ q k _ _ _ _ _ _ hn hq hk hl1 hl2 hl3 hε0 hε1 hconn hdeg hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact randomEdgeGraphK_deg hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hdeg hl1 hl2 hl3 hT

end StrongKDesign

end
