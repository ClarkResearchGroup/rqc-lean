import Misc.Designs.Architectures.Expander.RandomEdgeExp.Assembly
import Misc.Designs.StrongKDesign.Middle.PathGapPos

/-!
# Single-log strong `k`-designs from random edges of an expander: the Statement-file theorem

Proof of the proposition of `Misc/Designs/Architectures/Expander/RandomEdgeExpanderStatement.lean`. It is the result of
`Misc/Designs/Architectures/Expander/RandomEdgeExp/Assembly.lean` at the lower bound `Δ = pathGap q k` on the path gap, which is
admissible by `pathGapGe_pathGap` (`Designs/KCopies/Step2GatesToRegion/PathGapBasic.lean`) and positive by
`pathGap_pos`.

## Main results

* `randomEdgeExpanderKGapAll : RandomEdgeExpanderKGapAll` (Theorem RE′: every `n ≥ 2`).

The proofs of Theorem RE (under `SleLarge`) and of its middle theorem are in
`Misc/Designs/StrongKDesign/RandomEdgeExpanderFree.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Theorem RE′ (every `n ≥ 2`), path-gap form.** -/
theorem randomEdgeExpanderKGapAll : RandomEdgeExpanderKGapAll := by
  intro _ q k _ _ _ _ _ _ hn hq hk hd hh hε0 hε1 hconn hdeg hexp hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact randomEdgeExpanderK_mid hn hq hk hd hh hε0 hε1 hΔ (pathGapGe_pathGap q k) hconn hdeg hexp hT

end StrongKDesign

end
