import Designs.Graphs.ExpansionStatement
import Designs.Graphs.StaircaseStatement
import Designs.Model.PathGapStatement
import Designs.Model.MiddleWinStatement
import Designs.Model.WindowsStatement

/-!
# Graph windows: definition

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

A *graph window* of a graph `G` (`GraphWin G g`) is a `g`-sweep (`IsGSweep g`) in which every edge of `G` is a gate,
in either orientation. The statements about consecutive sweeps of a connected graph use it through `GraphSweep`
(`Designs/Model/SweepStatement.lean`).

The constants of the single-log theorem for graph windows on expanders are in
`Misc/Designs/StrongKDesign/Graph/ExpanderSingleLogStatement.lean`, its statements in
`Misc/Designs/Architectures/Expander/ExpanderSingleLogStatement.lean`.

## Main definitions

* `GraphWin G g`: a graph window.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- A graph window: a `g`-sweep in which every edge of `G` is a gate, in either orientation. -/
def GraphWin {n : ℕ} (G : SimpleGraph (Fin n)) (g : ℕ) (B : List (Edge n)) : Prop :=
  IsGSweep g B ∧ ∀ u v, G.Adj u v → ∃ e ∈ B, edgeSym e = s(u, v)

end StrongKDesign

end
