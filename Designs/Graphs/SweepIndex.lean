import Designs.Graphs.GraphWindow
import Designs.Model.SweepStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.BlockSums
import Designs.KCopies.Step1EntropyGrows.Prefix

/-!
# Edge terms at the end of one graph sweep

For a graph sweep `B` of `G` (`GraphSweep G g B`) every site lies in at most `g + 1` gates (`card_siteIdx_le`), and
the degree of `G` is at most `g + 1`. This file bounds the edge terms at the end of the sweep by the entropy produced in
the sweep (estimate (26) of `Notes/strong_designs_unified.pdf`). The edge terms at times inside the sweep (27) are in
`Designs/KCopies/Step7CloseRecursion/EdgeTerms.lean`.

## Main results

* `card_siteIdx_le`, `card_inc_le`: gates and edges at a site;
* `sum_edge_touch_le`: the production of the gates near an edge, summed over the edges;
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n g : ℕ}

/-! ## Gates at a site -/

/-- The gates `i < |B|` that act on the site `v`. -/
def siteIdx (B : List (Edge n)) (v : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin B.length => v = (B.get i).1.1 ∨ v = (B.get i).1.2).map Fin.valEmbedding

theorem mem_siteIdx {B : List (Edge n)} {v : Fin n} {i : ℕ} :
    i ∈ siteIdx B v ↔ ∃ h : i < B.length, v = (B[i]'h).1.1 ∨ v = (B[i]'h).1.2 := by
  simp only [siteIdx, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨j, h, rfl⟩
    exact ⟨j.2, h⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨i, h⟩, h', rfl⟩

/-- Every site lies in at most `g + 1` gates of a `g`-sweep. -/
theorem card_siteIdx_le {B : List (Edge n)} (hB : IsGSweep g B) (v : Fin n) : (siteIdx B v).card ≤ g + 1 := by
  rw [siteIdx, Finset.card_map]
  set I := Finset.univ.filter fun i : Fin B.length => v = (B.get i).1.1 ∨ v = (B.get i).1.2 with hI
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · have hm := Finset.min'_mem I h
    set m := I.min' h
    have hsub : I ⊆ insert m (Finset.univ.filter fun j : Fin B.length => m < j ∧ Touches (B.get m) (B.get j)) := by
      intro j hj
      rcases (Finset.min'_le I j hj).eq_or_lt with h1 | h1
      · rw [← h1]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩)
        have h2 := (Finset.mem_filter.1 hm).2
        have h3 := (Finset.mem_filter.1 hj).2
        unfold Touches
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [← h2, ← h3] <;> tauto
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    exact Nat.add_le_add_right (hB.2 m).1 1

/-- The gates that share a site with the pair `z`. -/
def touchIdx (B : List (Edge n)) (z : Sym2 (Fin n)) : Finset ℕ := z.toFinset.biUnion (siteIdx B)

theorem card_toFinset_le_two (z : Sym2 (Fin n)) : z.toFinset.card ≤ 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    refine (Finset.card_le_card (t := {a, b}) fun x hx => ?_).trans Finset.card_le_two
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    simpa using hx

theorem card_touchIdx_le {B : List (Edge n)} (hB : IsGSweep g B) (z : Sym2 (Fin n)) :
    (touchIdx B z).card ≤ 2 * (g + 1) := by
  refine (Finset.card_biUnion_le_card_mul _ _ (g + 1) fun v _ => card_siteIdx_le hB v).trans ?_
  exact Nat.mul_le_mul_right _ (card_toFinset_le_two z)

theorem lt_of_mem_touchIdx {B : List (Edge n)} {z : Sym2 (Fin n)} {i : ℕ} (h : i ∈ touchIdx B z) :
    i < B.length := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.1 h
  exact (mem_siteIdx.1 hv).1

/-- The edges of `G` at the site `v`. -/
theorem card_inc_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    (v : Fin n) : (G.edgeFinset.filter fun z => v ∈ z).card ≤ g + 1 := by
  classical
  refine le_trans ?_ (card_siteIdx_le hB.1 v)
  have hsub : (G.edgeFinset.filter fun z => v ∈ z) ⊆
      (siteIdx B v).image fun i => if h : i < B.length then edgeSym (B[i]'h) else s(v, v) := by
    intro z hz
    obtain ⟨hzE, hvz⟩ := Finset.mem_filter.1 hz
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hvz
    have hadj : G.Adj v w := by simpa using hzE
    obtain ⟨e, he, hes⟩ := hB.2 v w hadj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine Finset.mem_image.2 ⟨i, mem_siteIdx.2 ⟨hi, ?_⟩, by simp only [hi, ↓reduceDIte]; exact hes⟩
    have h1 : v ∈ edgeSym B[i] := by rw [hes]; exact Sym2.mem_mk_left _ _
    exact Sym2.mem_iff.1 h1
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The terms of the gates near an edge, summed over the edges of `G`. -/
theorem sum_edge_touch_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B : List (Edge n)} (hB : GraphWin G g B)
    {l : ℕ → ℝ} (hl : ∀ j < B.length, 0 ≤ l j) :
    ∑ z ∈ G.edgeFinset, ∑ j ∈ touchIdx B z, l j ≤ 2 * ((g : ℝ) + 1) * ∑ j ∈ Finset.range B.length, l j := by
  classical
  have h1 : ∑ z ∈ G.edgeFinset, ∑ j ∈ touchIdx B z, l j =
      ∑ j ∈ Finset.range B.length, ∑ z ∈ G.edgeFinset.filter fun z => j ∈ touchIdx B z, l j := by
    refine Finset.sum_comm' fun z j => ?_
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, lt_of_mem_touchIdx h.2⟩, fun h => h.1⟩
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hl j hj')
  have hsub : (G.edgeFinset.filter fun z => j ∈ touchIdx B z) ⊆
      (G.edgeFinset.filter fun z => (B[j]'hj').1.1 ∈ z) ∪ G.edgeFinset.filter fun z => (B[j]'hj').1.2 ∈ z := by
    intro z hz
    obtain ⟨hzE, h⟩ := Finset.mem_filter.1 hz
    obtain ⟨v, hv, hjv⟩ := Finset.mem_biUnion.1 h
    rw [Sym2.mem_toFinset] at hv
    obtain ⟨_, h2⟩ := mem_siteIdx.1 hjv
    rcases h2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hzE, h2 ▸ hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hzE, h2 ▸ hv⟩)
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h3 := card_inc_le hB (B[j]'hj').1.1
  have h4 := card_inc_le hB (B[j]'hj').1.2
  have h5 : (G.edgeFinset.filter fun z => j ∈ touchIdx B z).card ≤ 2 * (g + 1) := by omega
  exact_mod_cast h5

end StrongKDesign

end
