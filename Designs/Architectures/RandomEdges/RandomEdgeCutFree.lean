import Architectures.RandomEdges.RandomEdgeCutStatement
import Architectures.RandomEdges.RandomEdgeExp.CutMiddle

/-!
# Random edges of a `c`-edge-connected graph: the Statement-file theorems

Proofs of the three propositions of `Architectures/RandomEdges/RandomEdgeCutStatement.lean`. They are the results
of `Architectures/RandomEdges/RandomEdgeExp/CutMiddle.lean` at the lower bound `Δ = pathGap q k` on the path gap,
which is admissible by `pathGapGe_pathGap` (`StrongKDesign/Middle/PathGapSanity.lean`) and positive by hypothesis.

## Main results

* `randomEdgeCutMiddle : RandomEdgeCutMiddle` (middle on large systems);
* `randomEdgeCutMiddleAll : RandomEdgeCutMiddleAll` (middle on every system size);
* `randomEdgeGraphKLiftCut : RandomEdgeGraphKLiftCut` (a `k = 2` seed lifts to strong `k`-error).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for random edges of a `c`-edge-connected graph, path-gap form.** -/
theorem randomEdgeCutMiddle : RandomEdgeCutMiddle := by
  intro _ q k _ _ _ _ _ _ hn hq hk hθ hθ2 hΔ hconn hc hL hW hb
  exact middleRE_cut hq hk hn hΔ (pathGapGe_pathGap q k) hθ hθ2 hconn hc hL hW hb

/-- **Middle theorem for random edges of a `c`-edge-connected graph on every system size, path-gap form.** -/
theorem randomEdgeCutMiddleAll : RandomEdgeCutMiddleAll := by
  intro _ q k _ _ _ _ _ _ hn hq hk hθ hθ2 hΔ hconn hc hW hb
  exact middleRE_cut_mid hq hk hn hΔ (pathGapGe_pathGap q k) hθ hθ2 hconn hc hW hb

/-- **Lifting a `k = 2` seed on a `c`-edge-connected graph, path-gap form.** -/
theorem randomEdgeGraphKLiftCut : RandomEdgeGraphKLiftCut := by
  intro _ q k _ _ _ _ _ _ hn hq hk hε0 hε1 hΔ hconn hc hL hP hT
  exact randomEdgeGraphK_lift_cut hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hc hL hP hT

end StrongKDesign

end
