import Designs.Model.LayeredSweepStatement

/-!
# Layered sweeps of a graph

* `LayeredSweep.firesOnce`: a layered sweep fires every edge exactly once.
* `LayeredSweep.reverse`: the reversed list of a layered sweep is a layered sweep with the same number of layers
  (`layers_reverse` is the statement about the layers alone).
-/

namespace StrongKDesign

open StrongDesign

variable {n χ : ℕ} {B : List (Edge n)}

theorem LayeredSweep.firesOnce {G : SimpleGraph (Fin n)} (h : LayeredSweep G χ B) : FiresOnce G B :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem layers_reverse
    (h : ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint) :
    ∃ Ls : List (List (Edge n)), Ls.length ≤ χ ∧ B.reverse = Ls.flatten ∧ ∀ L ∈ Ls, L.Pairwise GateDisjoint := by
  obtain ⟨Ls, h1, rfl, h3⟩ := h
  refine ⟨(Ls.map List.reverse).reverse, by simpa using h1, List.reverse_flatten, fun L hL => ?_⟩
  rw [List.mem_reverse, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  rw [List.pairwise_reverse]
  exact (h3 L' hL').imp fun h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem LayeredSweep.reverse {G : SimpleGraph (Fin n)} (h : LayeredSweep G χ B) : LayeredSweep G χ B.reverse := by
  obtain ⟨hadj, hcov, hnd, hlayers⟩ := h
  refine ⟨fun e he => hadj e (List.mem_reverse.1 he), fun u v huv => ?_, ?_, layers_reverse hlayers⟩
  · rw [List.map_reverse, List.mem_reverse]; exact hcov u v huv
  · rw [List.map_reverse]; exact List.nodup_reverse.2 hnd

end StrongKDesign
