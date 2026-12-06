import StrongKDesign.RandomEdgeExpanderStatement
import StrongKDesign.RandomEdgeExp.Assembly

/-!
# Single-log strong `k`-designs from random edges of an expander: the Statement-file theorems

Proofs of the three propositions of `StrongKDesign/RandomEdgeExpanderStatement.lean`. They are the results of
`StrongKDesign/RandomEdgeExp/Middle.lean` and `StrongKDesign/RandomEdgeExp/Assembly.lean` at the lower bound
`Δ = pathGap q k` on the path gap, which is admissible by `pathGapGe_pathGap`
(`StrongKDesign/Middle/PathGapSanity.lean`) and positive by hypothesis.

## Main results

* `middleRandomEdgeGapS : MiddleRandomEdgeGapS` (the middle theorem for random edges, under `SleLarge`);
* `randomEdgeExpanderKGapS : RandomEdgeExpanderKGapS` (Theorem RE: single-log strong `k`-designs under
  `SleLarge`);
* `randomEdgeExpanderKGapAll : RandomEdgeExpanderKGapAll` (Theorem RE′: every `n ≥ 2`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for random edges of an expander, path-gap form.** -/
theorem middleRandomEdgeGapS : MiddleRandomEdgeGapS := by
  intro _ q k _ _ _ _ _ _ _ hq hk hd hh hθ hθ2 hΔ hconn hdeg hexp hL hW hb
  exact middleRE_explicit hq (by omega) hd hh hΔ (pathGapGe_pathGap q k) hθ hθ2 hconn hdeg hexp hL hW hb

/-- **Theorem RE (single log for random edges of an expander), path-gap form.** -/
theorem randomEdgeExpanderKGapS : RandomEdgeExpanderKGapS := by
  intro _ q k _ _ _ _ _ _ hq hk hd hh hε0 hε1 hΔ hconn hdeg hexp hL hT
  exact randomEdgeExpanderK_explicit hq hk hd hh hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hdeg hexp hL hT

/-- **Theorem RE′ (every `n ≥ 2`), path-gap form.** -/
theorem randomEdgeExpanderKGapAll : RandomEdgeExpanderKGapAll := by
  intro _ q k _ _ _ _ _ _ hn hq hk hd hh hε0 hε1 hΔ hconn hdeg hexp hT
  exact randomEdgeExpanderK_mid hn hq hk hd hh hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hdeg hexp hT

end StrongKDesign

end
