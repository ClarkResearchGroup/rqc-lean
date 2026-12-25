import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.Implement
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed

/-!
# One sweep of all edges of a bounded-degree graph, in `2 D + 1` layers

For an edge colouring `ecol` of `G`, the colour classes are layers of disjoint gates whose concatenation is a sweep
of `G`
in the sense of `GraphSweep`: every edge occurs exactly once.

## Main results

* `colourLayers`: the layers of a coloured sweep;
* **`graphSweep_colourLayers`**: their concatenation is a `2 D`-sweep of a connected graph of degree at most `D`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

variable {n χ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ecol : Sym2 (Fin n) → Fin χ)

/-- One layer of gates for every colour. -/
def colourLayers : List (List (Edge n)) :=
  (List.finRange χ).map fun c => gatesOf (G.edgeFinset.filter fun z => ecol z = c)

theorem length_colourLayers : (colourLayers G ecol).length = χ := by
  simp [colourLayers]

theorem edge_of_mem_colourGates {c : Fin χ} {e : Edge n}
    (h : e ∈ gatesOf (G.edgeFinset.filter fun z => ecol z = c)) : edgeSym e ∈ G.edgeSet ∧ ecol (edgeSym e) = c := by
  have h' := mem_of_mem_gatesOf h
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at h'
  exact h'

theorem adj_of_mem_colourLayers {e : Edge n} (h : e ∈ (colourLayers G ecol).flatten) : G.Adj e.1.1 e.1.2 := by
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 h
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hl
  exact (edge_of_mem_colourGates G ecol hel).1

theorem pairwise_colourLayers
    (hecol : ∀ z ∈ G.edgeSet, ∀ z' ∈ G.edgeSet, z ≠ z' → (∃ v, v ∈ z ∧ v ∈ z') → ecol z ≠ ecol z') :
    ∀ M ∈ colourLayers G ecol, M.Pairwise GateDisjoint := by
  intro M hM
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hM
  have h : (gatesOf (G.edgeFinset.filter fun z => ecol z = c)).Pairwise fun e f => edgeSym e ≠ edgeSym f :=
    List.pairwise_map.1 (nodup_edgeSym_gatesOf _)
  refine h.imp_of_mem fun {e f} he hf hne => ?_
  have hne' : ecol (edgeSym e) = ecol (edgeSym f) :=
    (edge_of_mem_colourGates G ecol he).2.trans (edge_of_mem_colourGates G ecol hf).2.symm
  have key : ∀ v, v ∈ edgeSym e → v ∈ edgeSym f → False := fun v hv hv' =>
    hecol _ (edge_of_mem_colourGates G ecol he).1 _ (edge_of_mem_colourGates G ecol hf).1 hne ⟨v, hv, hv'⟩ hne'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact key e.1.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_left _ _)
  · exact key e.1.1 (Sym2.mem_mk_left _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)
  · exact key e.1.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_left _ _)
  · exact key e.1.2 (Sym2.mem_mk_right _ _) (by rw [h]; exact Sym2.mem_mk_right _ _)

theorem exists_mem_colourLayers {u v : Fin n} (h : G.Adj u v) :
    ∃ e ∈ (colourLayers G ecol).flatten, edgeSym e = s(u, v) := by
  have hz : s(u, v) ∈ G.edgeFinset.filter fun z => ecol z = ecol s(u, v) := by
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨h, rfl⟩
  obtain ⟨e, he, hes⟩ := exists_mem_gatesOf hz (by rw [Sym2.mk_isDiag_iff]; exact h.ne)
  exact ⟨e, List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨ecol s(u, v), List.mem_finRange _, rfl⟩, he⟩, hes⟩

theorem nodup_colourLayers : ((colourLayers G ecol).flatten.map edgeSym).Nodup := by
  rw [colourLayers, ← List.flatMap_def, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun c _ => nodup_edgeSym_gatesOf _, (List.nodup_finRange χ).imp fun {c c'} hne => ?_⟩
  intro z hz hz'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hz'
  refine hne ((edge_of_mem_colourGates G ecol he).2.symm.trans ?_)
  rw [← hfe]
  exact (edge_of_mem_colourGates G ecol hf).2

/-- **The coloured sweep is a graph sweep.** -/
theorem graphSweep_colourLayers (hG : G.Connected) {D : ℕ} (hΔ : ∀ v, G.degree v ≤ D) :
    GraphSweep G (2 * D) (colourLayers G ecol).flatten := by
  have hadj : ∀ e ∈ (colourLayers G ecol).flatten, G.Adj e.1.1 e.1.2 := fun e he =>
    adj_of_mem_colourLayers G ecol he
  have hsite := siteLe_of_nodup hΔ hadj (nodup_colourLayers G ecol)
  refine ⟨⟨⟨?_, fun i => hsite.touch i⟩, fun u v huv => exists_mem_colourLayers G ecol huv⟩, hadj⟩
  refine hG.mono fun u v huv => ?_
  obtain ⟨e, he, hes⟩ := exists_mem_colourLayers G ecol huv
  rw [gateGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨e, he, hes.symm⟩, huv.ne⟩

end Chosen

end StrongKDesign

end
