import Misc.Designs.StrongKDesign.RandomEdgeExpanderStatement
import Misc.Designs.StrongKDesign.RandomEdgeExp.Assembly
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# Strong `k`-designs from random edges of an expander under `SleLarge`: the Statement-file theorems

Proofs of the two propositions of `Misc/Designs/StrongKDesign/RandomEdgeExpanderStatement.lean`. They are the results of
`Misc/Designs/Architectures/Expander/RandomEdgeExp/Middle.lean` and
`Misc/Designs/StrongKDesign/RandomEdgeExp/Assembly.lean` at the lower bound
`Δ = pathGap q k` on the path gap, which is admissible by `pathGapGe_pathGap`
(`Misc/Designs/StrongKDesign/Middle/PathGapSanity.lean`) and positive by `pathGap_pos`.

## Main results

* `middleRandomEdgeGapS : MiddleRandomEdgeGapS` (the middle theorem for random edges, under `SleLarge`);
* `randomEdgeExpanderKGapS : RandomEdgeExpanderKGapS` (Theorem RE: single-log strong `k`-designs under
  `SleLarge`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for random edges of an expander, path-gap form.** -/
theorem middleRandomEdgeGapS : MiddleRandomEdgeGapS := by
  intro _ q k _ _ _ _ _ _ _ hq hk hd hh hθ hθ2 hconn hdeg hexp hL hW hb
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact middleRE_explicit hq (by omega) hd hh hΔ (pathGapGe_pathGap q k) hθ hθ2 hconn hdeg hexp hL hW hb

/-- **Theorem RE (single log for random edges of an expander), path-gap form.** -/
theorem randomEdgeExpanderKGapS : RandomEdgeExpanderKGapS := by
  intro _ q k _ _ _ _ _ _ hq hk hd hh hε0 hε1 hconn hdeg hexp hL hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact randomEdgeExpanderK_explicit hq hk hd hh hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hdeg hexp hL hT

end StrongKDesign

end
