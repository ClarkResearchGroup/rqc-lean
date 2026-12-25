import Misc.Designs.Architectures.RandomEdges.RandomEdgeExp.SingleMiddle
import Misc.Designs.StrongKDesign.Middle.PathGapPos

/-!
# Random edges of any connected graph, single-log middle: the Statement-file theorems

Proofs of the three propositions of `Misc/Designs/Architectures/RandomEdges/RandomEdgeSingleStatement.lean`. They are the results
of `Misc/Designs/Architectures/RandomEdges/RandomEdgeExp/SingleMiddle.lean` at the lower bound `Δ = pathGap q k` on the path gap,
which is admissible by `pathGapGe_pathGap` (`Designs/KCopies/Step2GatesToRegion/PathGapBasic.lean`) and positive by
`pathGap_pos`.

## Main results

* `randomEdgeSingleMiddle : RandomEdgeSingleMiddle` (single-log middle on large systems);
* `randomEdgeSingleMiddleAll : RandomEdgeSingleMiddleAll` (middle on every system size);
* `randomEdgeGraphKLiftSingle : RandomEdgeGraphKLiftSingle` (a `k = 2` seed lifts to strong `k`-error).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Single-log middle theorem for random edges of any connected graph, path-gap form.** -/
theorem randomEdgeSingleMiddle : RandomEdgeSingleMiddle := by
  intro _ q k _ _ _ _ _ hn hq hk hθ hθ2 hconn hL hW hb
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact middleRE_single hq hk hn hΔ (pathGapGe_pathGap q k) hθ hθ2 hconn hL hW hb

/-- **Middle theorem for random edges of any connected graph on every system size, path-gap form.** -/
theorem randomEdgeSingleMiddleAll : RandomEdgeSingleMiddleAll := by
  intro _ q k _ _ _ _ _ hn hq hk hθ hθ2 hconn hW hb
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact middleRE_single_mid hq hk hn hΔ (pathGapGe_pathGap q k) hθ hθ2 hconn hW hb

/-- **Lifting a `k = 2` seed on any connected graph with the single-log middle, path-gap form.** -/
theorem randomEdgeGraphKLiftSingle : RandomEdgeGraphKLiftSingle := by
  intro _ q k _ _ _ _ _ hn hq hk hε0 hε1 hconn hL hP hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact randomEdgeGraphK_lift_single hn hq hk hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hL hP hT

end StrongKDesign

end
