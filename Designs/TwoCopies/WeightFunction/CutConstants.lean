import Designs.TwoCopies.Criteria.RandomEdgeSameTypes
import Designs.Model.TwoQueries.SameTypeTimeStatement
import Designs.TwoCopies.WeightFunction.WeightRandomEdges
import Designs.TwoCopies.WeightFunction.CutGain

/-!
# Cut constants of independently sampled edges

On a connected graph every non-absorbed set is crossed by an edge, whose two orientations carry weight at least `w_min`.
`strongDesignRandomEdgeVol` (`Designs/Strong/Additive/SecondMoments/RandomEdges/Volume.lean`) uses this cut constant.

## Main results

* `not_absorbed_singleton`: a single site is not absorbed, for `n ≥ 2`.
* `wmin_le_cutW`: every non-absorbed set has cut weight at least `w_min`.

The thresholds of Theorem R for a cut constant (`theoremR_threshold_le_cut`, `sum_offSite_pow_le_cut`) and the version
with a sparsest-cut constant (`strongDesignRandomEdge`) are in `Misc/Designs/StrongDesign/RandomEdge/ProofStrong.lean`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-! ## Cuts -/

theorem not_absorbed_singleton (hn : 2 ≤ n) (v : Fin n) : ¬ Absorbed ({v} : Finset (Fin n)) := by
  rintro (h | h)
  · exact Finset.singleton_ne_empty v h
  · have := congrArg Finset.card h
    simp at this
    omega

/-- On a connected graph, every cut of `w` is at least `w_min` when `w_min ≤ w(x, y) + w(y, x)` on every edge. -/
theorem wmin_le_cutW {G : SimpleGraph (Fin n)} (hG : G.Connected) (w : Edge n → ℝ) (hw : ∀ e, 0 ≤ w e) {wmin : ℝ}
    (hwe : ∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) {A : Finset (Fin n)}
    (hA : ¬ Absorbed A) : wmin ≤ cutW w A := by
  obtain ⟨x, hx⟩ : A.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    exact hA (Or.inr (Finset.eq_univ_iff_forall.2 fun y => by_contra fun hy => h ⟨y, hy⟩))
  obtain ⟨p⟩ := hG.preconnected x y
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (A : Set (Fin n)) (Finset.mem_coe.2 hx)
    (fun h => hy (Finset.mem_coe.1 h))
  have hd1' : d.fst ∈ A := Finset.mem_coe.1 hd1
  have hd2' : d.snd ∉ A := fun h => hd2 (Finset.mem_coe.2 h)
  let e : Edge n := ⟨(d.fst, d.snd), d.adj.ne⟩
  have hne : e ≠ edgeSwap e := fun h => d.adj.ne (congrArg (fun f : Edge n => f.1.1) h)
  have hc1 : IsConflict A e := Or.inl ⟨hd1', hd2'⟩
  have hc2 : IsConflict A (edgeSwap e) := Or.inr ⟨hd2', hd1'⟩
  calc wmin ≤ w e + w (edgeSwap e) := hwe e d.adj
    _ = ∑ f ∈ ({e, edgeSwap e} : Finset (Edge n)), w f := (Finset.sum_pair hne).symm
    _ ≤ cutW w A := by
      unfold cutW
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => hw f
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc1⟩
      · rw [Finset.mem_singleton.1 hf]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2⟩

end StrongDesign
