import Designs.Graphs.EdgeColouring
import Misc.Designs.Architectures.Expander.TileDefs
import Misc.Designs.StrongKDesign.Graph.Expander.Coloring
import Misc.Designs.StrongKDesign.BlockMiddle.TileTree
import Designs.KCopies.HilbertSchmidt.BlockSweeps

/-!
# Block sweeps from matching layers

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. A connected block `B` of a graph `G` of maximum degree `≤ D` has a
sweep made of at most `2D − 1` matching layers.

## Main results

* `DegLe_restrG`: the restriction of `G` to a set has degree `≤ D` if `G` has.
* `sweep_count_le`: for a duplicate-free list `T` whose members are the edges of `G`, every gate shares a site with at
  most `2D − 2` later and at most `2D − 2` earlier gates.
* `exists_blockSweep_layers`: a connected block has matching layers (at most `2D − 1`, along edges of `G`) whose
  concatenation, and the reverse of it, is an `IsBlockSweep (2D − 2)` of the block.
-/

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

theorem DegLe_restrG {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D) (B : Finset (Fin n)) :
    DegLe (restrG G B) D := by
  intro v
  refine le_trans (Finset.card_le_card ?_) (hD v)
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hw.2.2

theorem sweep_count_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD : DegLe G D)
    {T : List (Edge n)} (hT : T.Nodup) (hmem : ∀ e, e ∈ T ↔ e ∈ gEdges G) (i : Fin T.length) :
    (Finset.univ.filter fun j : Fin T.length => i < j ∧ Touches (T.get i) (T.get j)).card ≤ 2 * D - 2 ∧
    (Finset.univ.filter fun j : Fin T.length => j < i ∧ Touches (T.get i) (T.get j)).card ≤ 2 * D - 2 := by
  have hei : T.get i ∈ gEdges G := (hmem _).1 (List.get_mem T i)
  have key : ∀ P : Fin T.length → Prop, [DecidablePred P] → (∀ j, P j → j ≠ i ∧ Touches (T.get i) (T.get j)) →
      (Finset.univ.filter P).card ≤ 2 * D - 2 := by
    intro P _ hP
    refine le_trans (Finset.card_le_card_of_injOn (fun j => T.get j) ?_ ?_) (card_touching_le hD hei)
    · intro j hj
      have hj' := hP j (Finset.mem_filter.1 hj).2
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨(hmem _).1 (List.get_mem T j), fun h => hj'.1 ?_, hj'.2⟩
      exact (hT.get_inj_iff.1 h)
    · intro a _ b _ h
      exact hT.get_inj_iff.1 h
  exact ⟨key _ fun j hj => ⟨ne_of_gt hj.1, hj.2⟩, key _ fun j hj => ⟨ne_of_lt hj.1, hj.2⟩⟩

theorem isBlockSweep_of_mem {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} {B : Finset (Fin n)}
    (hD : DegLe (restrG G B) D) (hB : ConnIn G B) {T : List (Edge n)} (hT : T.Nodup)
    (hmem : ∀ e, e ∈ T ↔ e ∈ gEdges (restrG G B)) : IsBlockSweep (2 * D - 2) B T := by
  refine ⟨?_, ?_, fun i => sweep_count_le hD hT hmem i⟩
  · intro e he
    have := ((mem_gEdges.1 ((hmem e).1 he)).2 : (restrG G B).Adj _ _)
    exact ⟨this.1, this.2.1⟩
  · intro x hx y hy
    rw [gateGraph_eq_of_mem hmem]
    exact hB x hx y hy

theorem exists_blockSweep_layers {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {D : ℕ} (hD2 : 2 ≤ D)
    (hD : DegLe G D) {B : Finset (Fin n)} (hB : ConnIn G B) :
    ∃ layers : List (List (Edge n)), layers.length ≤ 2 * D - 1 ∧
      (∀ L ∈ layers, L.Pairwise fun e f => ¬ Touches e f) ∧ (∀ L ∈ layers, ∀ e ∈ L, G.Adj e.1.1 e.1.2) ∧
      IsBlockSweep (2 * D - 2) B layers.flatten ∧ IsBlockSweep (2 * D - 2) B layers.flatten.reverse := by
  have hD' := DegLe_restrG hD B
  obtain ⟨layers, hlen, hpw, hnd, hmem⟩ := exists_matching_layers hD' (by omega)
  refine ⟨layers, hlen.le, hpw, ?_, isBlockSweep_of_mem hD' hB hnd hmem, ?_⟩
  · intro L hL e he
    have := (mem_gEdges.1 ((hmem e).1 (List.mem_flatten.2 ⟨L, hL, he⟩))).2
    exact this.2.2
  · exact isBlockSweep_of_mem hD' hB (List.nodup_reverse.2 hnd) (fun e => by rw [List.mem_reverse]; exact hmem e)

end StrongKDesign
