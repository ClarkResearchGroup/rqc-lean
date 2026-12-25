import StrongKDesign.Graph.ExpanderSingleLogStatement
import StrongKDesign.Graph.Expander.Coloring
import StrongKDesign.Hyp
import StrongKDesign.Rows.Statement
import StrongDesign.Core.Windows
import StrongKDesign.Rows.Path
import StrongKDesign.Middle.ArbReverse
import StrongKDesign.Middle.ArbRoute

/-!
# Graph windows

A graph window `GraphWin G g B` (`StrongKDesign/Graph/ExpanderSingleLogStatement.lean`) is a `g`-sweep `B` in which
every edge of `G` is a gate, in either orientation.

## Main results

* `GraphWin.reverse`: the reverse of a graph window is a graph window.
* `isWindow_gEdges`: the edges of a connected graph, listed once each, form a window.

The wall-cost expansion of a graph window of an expander (`graphWin_expanderSweep`) is in
`Misc/Designs/StrongKDesign/Graph/Cells/GraphWindow.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Graph windows -/

theorem GraphWin.reverse {G : SimpleGraph (Fin n)} {g : ℕ} {B : List (Edge n)} (hB : GraphWin G g B) :
    GraphWin G g B.reverse :=
  ⟨isGSweep_reverse hB.1, fun u v huv => by
    obtain ⟨e, he, hs⟩ := hB.2 u v huv
    exact ⟨e, List.mem_reverse.2 he, hs⟩⟩

/-- The edges of a connected graph, listed once each, form a window. -/
theorem isWindow_gEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) :
    IsWindow (gEdges G).toList := by
  unfold IsWindow
  rw [gateGraph_eq_of_mem fun e => Finset.mem_toList]
  exact hconn

end StrongKDesign

end
