import RqcLean.Graph.TreeListing
import StrongKDesign.Middle.ArbBase

/-!
# Every window has a virtual path

Brief `Notes/plans/ARB_BRIEF.md`, track T1. For a window `B` (a gate list whose graph is connected) we build a
`VPath B` from the listing of `Rqc.exists_listing_cube` applied to `gateGraph B`: the order `v` is the listing,
the path of the virtual pair `j` is the jump path `π j` (2–4 sites along gates of `B`), and each gate index is
used by at most 2 jump steps (the structure asks for 3).

## Main results

* `vPath_exists`: `2 ≤ n → IsWindow B → Nonempty (VPath B)`.
-/

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- **Virtual paths exist** for every window. -/
theorem vPath_exists (hn : 2 ≤ n) {B : List (Edge n)} (hB : IsWindow B) : Nonempty (VPath B) := by
  classical
  obtain ⟨L, π, hnd, hmem, hπ, hcong⟩ := Rqc.exists_listing_cube (G := gateGraph B) hB
  have hlen : L.length = n := by
    have h := List.toFinset_card_of_nodup hnd
    rw [show L.toFinset = Finset.univ from Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hmem x),
      Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  let v : Fin n ≃ Fin n := (finCongr hlen.symm).trans (hnd.getEquivOfForallMemList L hmem)
  have hv : ∀ (j : ℕ) (hj : j < n), v ⟨j, hj⟩ = L[j]'(by omega) := fun _ _ => rfl
  have hj1 : ∀ j : Fin (n - 1), j.1 + 1 < L.length := fun j => by have := j.2; omega
  -- the gates of the jump steps
  have hgate : ∀ (j : Fin (n - 1)) (i : Fin ((π j).length - 1)), ∃ m : Fin B.length,
      edgeSym (B.get m) = s((π j)[i.1]'(by have := i.2; omega), (π j)[i.1 + 1]'(by have := i.2; omega)) := by
    intro j i
    have hc := List.isChain_iff_getElem.1 (hπ j (hj1 j)).2.2.2.2.2 i.1 (by have := i.2; omega)
    rw [gateGraph, SimpleGraph.fromEdgeSet_adj] at hc
    obtain ⟨⟨e, he, hze⟩, -⟩ := hc
    obtain ⟨m, rfl⟩ := List.mem_iff_get.1 he
    exact ⟨m, hze.symm⟩
  choose gateF hgateF using hgate
  refine ⟨{
    v := v
    len := fun j => (π j).length
    two_le_len := fun j => (hπ j (hj1 j)).2.2.2.1
    len_le_four := fun j => (hπ j (hj1 j)).2.2.2.2.1
    seg := fun j => ⟨fun i => (π j)[i.1], fun i i' h => Fin.ext (((hπ j (hj1 j)).2.2.1.getElem_inj_iff).1 h)⟩
    ends_mem := fun j => ?_
    gate := gateF
    gate_sym := fun j i => hgateF j i
    cong := fun m => ?_ }⟩
  · obtain ⟨h1, h2, -⟩ := hπ j (hj1 j)
    rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at h1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at h2
    obtain ⟨h1', e1⟩ := h1
    obtain ⟨h2', e2⟩ := h2
    refine ⟨⟨⟨0, h1'⟩, ?_⟩, ⟨⟨(π j).length - 1, h2'⟩, ?_⟩⟩
    · simp only [vEdge, hv]
      exact e1
    · simp only [vEdge, hv]
      exact e2
  · set z := edgeSym (B.get m)
    calc _ ≤ (Finset.univ.filter fun x : (Σ j : Fin (n - 1), Fin ((π j).length - 1)) =>
            s((π x.1)[x.2.1]'(by have := x.2.2; omega),
              (π x.1)[x.2.1 + 1]'(by have := x.2.2; omega)) = z).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← hgateF, hx]
      _ = ∑ j : Fin (n - 1), (Rqc.listEdges (π j)).count z := by
          simp_rw [Rqc.count_listEdges_eq_card]
          rw [← Finset.card_sigma]
          congr 1
          ext x
          simp
      _ ≤ 3 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => (Rqc.listEdges (π j)).count z) (n - 1)]
          have := hcong z
          rw [hlen] at this
          omega

end StrongKDesign
