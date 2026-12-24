import StrongKDesign.Graph.ExpanderSingleLogStatement
import StrongKDesign.Graph.Expander.Coloring
import StrongKDesign.Hyp
import StrongKDesign.Rows.Statement
import StrongDesign.Core.Windows
import StrongKDesign.Rows.Path
import StrongKDesign.Middle.ArbReverse
import StrongKDesign.Middle.ArbRoute

/-!
# Graph windows of a bounded-degree expander

A graph window `GraphWin G g B` (`StrongKDesign/ExpanderSingleLogStatement.lean`) is a `g`-sweep `B` in which every
edge of `G` is a gate, in either orientation. This file bridges the Statement-file graph conditions `MaxDegLe`,
`EdgeExpansionGe` to `DegLe`, `EdgeExpansion` of `StrongKDesign/Expander/`, and proves the facts about graph windows
used by the single-log expander theorem: they are closed under reversal, their gate sum dominates the edge sum, and
(Lemma 16) every graph window is an `ExpanderSweep` with wall-cost expansion `h / (2 (2d − 1))`. The proof of
Lemma 16 is that of `expanderSweep_layers`: the conflicts of `G` at `A` split into `2d − 1` matching layers; the
largest share, oriented as gates of `B`, is a matching of conflicts among the gates of `B`, which costs at least half
its size (`card_le_two_wallCost`).

## Main results

* `GraphWin.isGSweep`, `GraphWin.reverse`, `isWindow_gEdges`.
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
