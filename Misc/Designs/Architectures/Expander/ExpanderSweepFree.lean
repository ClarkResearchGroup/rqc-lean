import Misc.Designs.Architectures.Expander.ExpanderSweepStatement
import Misc.Designs.Architectures.Expander.ExpanderSingleLogFree
import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.Architectures.Expander.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.Graph.Cells.GraphWindow
import Misc.Designs.StrongKDesign.Graph.Expander.Coloring
import Misc.Designs.StrongKDesign.Graph.Expander.Sweep

/-!
# Strong `k`-designs from a repeated sweep of a bounded-degree expander: proof

A greedy edge colouring (`exists_matching_layers`) splits the edges of `G` into at most `2D − 1` matching layers. Their
concatenation contains every edge once and is a `(2D − 2)`-sweep, hence a graph window, and `expanderGraphKGapAll`
applies to its repetitions.

## Main results

* `exists_graphWin_layers`: a graph window made of at most `2D − 1` matching layers;
* `expanderKSweepGap : ExpanderKSweepGap`.
-/

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The edges of `G`, split into at most `2D − 1` matching layers, form a graph window with overlap `2D − 2`. -/
theorem exists_graphWin_layers {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D) (hD1 : 1 ≤ D)
    (hconn : G.Connected) :
    ∃ layers : List (List (Edge n)), layers.length ≤ 2 * D - 1 ∧ (∀ l ∈ layers, IsMatchingLayer G l) ∧
      GraphWin G (2 * D - 2) layers.flatten := by
  obtain ⟨layers, hlen, hmatch, hnd, hmem⟩ := exists_matching_layers hD hD1
  refine ⟨layers, hlen.le, fun l hl => ⟨fun e he => ?_, hmatch l hl⟩, isGSweep_of_mem hD hconn hnd hmem,
    fun u v huv => ?_⟩
  · exact (mem_gEdges.1 ((hmem e).1 (List.mem_flatten.2 ⟨l, hl, he⟩))).2
  · obtain ⟨e, he, hs⟩ := exists_gEdge_of_adj huv
    exact ⟨e, (hmem e).2 he, hs⟩

/-- **Strong `k`-designs from a repeated sweep of an expander.** -/
theorem expanderKSweepGap : ExpanderKSweepGap := by
  intro n D h G _ hn hD hh hconn hdeg hexp
  obtain ⟨layers, hlen, hmatch, hwin⟩ := exists_graphWin_layers (degLe_of_maxDegLe hdeg) (by omega) hconn
  refine ⟨layers, hlen, hmatch, fun q k R ε hq hk hε0 hε1 hR => ?_⟩
  refine expanderGraphKGapAll n q k (2 * D - 2) D h ε G R _ _ hn hq (by omega) hk (by omega) hh hε0 hε1 hconn
    hdeg hexp ?_ hR
  rw [hasWindows_get_iff]
  refine ⟨fun _ => [], fun _ => layers.flatten, fun _ => hwin, ?_⟩
  simp only [List.append_nil, List.ofFn_const, List.nil_append]

end StrongKDesign
