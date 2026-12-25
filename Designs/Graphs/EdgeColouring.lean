import Designs.Model.MiddleStatement

/-!
# Greedy edge colouring of a bounded-degree graph into matching layers

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, seed of the expander row. For a graph `G` on `Fin n` of maximum degree
`≤ D` (`1 ≤ D`) the edges of `G` are split into at most `2D − 1` matching layers (lists of edges that pairwise share no
site), by greedy colouring: an edge touches at most `2D − 2` other edges.

## Main definitions and results

* `DegLe G D`: every vertex has at most `D` neighbours; `gEdges G`: the edges of `G` as `Edge n`, each oriented from the
  smaller to the larger site.
* `gateGraph_flatten_eq`: the gate graph of `W` is `G`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- Every vertex of `G` has at most `D` neighbours. -/
def DegLe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter fun w => G.Adj v w).card ≤ D

/-- The edges of `G` as gates, each oriented from the smaller to the larger site. -/
def gEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2

theorem mem_gEdges {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : Edge n} :
    e ∈ gEdges G ↔ e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 := by
  simp [gEdges]

theorem Touches.symm' {e f : Edge n} (h : Touches e f) : Touches f e := by
  unfold Touches at *; tauto

theorem touches_comm {e f : Edge n} : Touches e f ↔ Touches f e := ⟨Touches.symm', Touches.symm'⟩

/-- Every adjacent pair of `G` is the sites of exactly the gate of `gEdges G` of that pair. -/
theorem exists_gEdge_of_adj {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u v : Fin n} (h : G.Adj u v) :
    ∃ e ∈ gEdges G, edgeSym e = s(u, v) := by
  rcases lt_or_gt_of_ne h.ne with huv | huv
  · refine ⟨⟨(u, v), h.ne⟩, ?_, rfl⟩
    exact mem_gEdges.2 ⟨huv, h⟩
  · refine ⟨⟨(v, u), h.ne'⟩, ?_, Sym2.eq_swap⟩
    exact mem_gEdges.2 ⟨huv, h.symm⟩

/-- The gate graph of any list whose members are exactly `gEdges G` is `G`. -/
theorem gateGraph_eq_of_mem {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {W : List (Edge n)}
    (hW : ∀ e, e ∈ W ↔ e ∈ gEdges G) : gateGraph W = G := by
  ext u v
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, hz⟩, huv⟩
    have := mem_gEdges.1 ((hW e).1 he)
    have h2 : s(u, v) = s(e.1.1, e.1.2) := hz
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]; exact this.2
    · rw [h3, h4]; exact this.2.symm
  · intro h
    obtain ⟨e, he, hz⟩ := exists_gEdge_of_adj h
    exact ⟨⟨e, (hW e).2 he, hz.symm⟩, h.ne⟩

end StrongKDesign
