import Misc.Designs.Architectures.Expander.ExpanderSingleLogStatement
import Misc.Designs.Architectures.Expander.ExpanderSingleLog
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement

/-!
# Single-log strong `k`-designs on bounded-degree expanders: the Statement-file theorems

Proofs of the three propositions of `Misc/Designs/Architectures/Expander/ExpanderSingleLogStatement.lean`. They are the
results of
`Misc/Designs/Architectures/Expander/ExpanderSingleLog.lean` at the lower bound `Δ = pathGap q k` on the path gap, which
is admissible by `pathGapGe_pathGap` (`Designs/KCopies/Step2GatesToRegion/PathGapBasic.lean`) and positive by
`pathGap_pos`.

## Main results

* `middleGraphGapS : MiddleGraphGapS` (the middle theorem on graph windows, under `SleLarge`);
* `expanderGraphKGapS : ExpanderGraphKGapS` (Theorem 1: single-log strong `k`-designs under `SleLarge`);
* `expanderGraphKGapAll : ExpanderGraphKGapAll` (Theorem 1′: every `n ≥ 2`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem on graph windows, path-gap form.** -/
theorem middleGraphGapS : MiddleGraphGapS := by
  intro _ q k _ _ _ _ _ _ hq hg hk hd hh hθ hθ2 hconn hdeg hexp hL
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact middleGraph_explicit hq hk hg hd hh hgap (pathGapGe_pathGap q k) hθ hθ2 hconn hdeg hexp hL

/-- **Theorem 1 (single log on expanders), path-gap form.** -/
theorem expanderGraphKGapS : ExpanderGraphKGapS := by
  intro _ q k _ _ _ _ _ _ _ _ S hq hg hk hd hh hε0 hε1 hconn hdeg hexp hL hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact expanderGraphK_explicit S hq hg hk hd hh hε0 hε1 hgap (pathGapGe_pathGap q k) hconn hdeg hexp hL hS hR

/-- **Theorem 1′ (every `n ≥ 2`), path-gap form.** -/
theorem expanderGraphKGapAll : ExpanderGraphKGapAll := by
  intro _ q k _ _ _ _ _ _ _ _ S hn hq hg hk hd hh hε0 hε1 hconn hdeg hexp hS hR
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact expanderGraphK_mid S hn hq hg hk hd hh hε0 hε1 hgap (pathGapGe_pathGap q k) hconn hdeg hexp hS hR

end StrongKDesign

end
