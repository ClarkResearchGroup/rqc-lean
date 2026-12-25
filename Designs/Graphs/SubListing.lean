import RqcLean.Graph.TreeListing
import Designs.Graphs.VirtualPath
import Designs.Graphs.ConnectedEdgeSets

/-!
# Listing of a connected edge set

For a connected set of edges `Γ` with vertex set `U` (`ConnOn Γ U`, `2 ≤ |U|`) we build a `SubVPath Γ U`: an order
`v : Fin n ≃ Fin n` of all sites whose first `|U|` positions are the sites of `U`, and for each consecutive pair
`(v j, v (j + 1))`, `j + 1 < |U|`, a path `seg j` of 2–4 sites along edges of `Γ` containing both ends, every edge of
`Γ` being used by at most 2 steps of these paths. It comes from `Rqc.exists_listing_cube` applied to the graph that
`Γ` induces on the subtype `↥U` (template: `vPath_exists`, `Designs/Graphs/VirtualPathExists.lean`).

## Main definitions

* `SubVPath Γ U`: the order, the paths and their properties.

## Main results

* `connOn_two_le_card`: a nonempty connected edge set has at least 2 endpoints.
* **`subVPath_exists`**: `ConnOn Γ U → 2 ≤ U.card → Nonempty (SubVPath Γ U)`.
-/

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- A listing of the sites of a connected edge set `Γ` with vertex set `U`: the order `v` puts the sites of `U`
first; the consecutive pair `j` of `v` (with `j + 1 < |U|`) lies on the path `seg j` of 2–4 sites, whose steps are
edges of `Γ`; every edge is used by at most 2 steps. -/
structure SubVPath (Γ : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) where
  v : Fin n ≃ Fin n
  sites : pathSitesV v 0 U.card = U
  len : Fin (U.card - 1) → ℕ
  two_le_len : ∀ j, 2 ≤ len j
  len_le_four : ∀ j, len j ≤ 4
  seg : (j : Fin (U.card - 1)) → Fin (len j) ↪ Fin n
  ends_mem : ∀ (j : Fin (U.card - 1)) (h : j.1 + 1 < n),
    (vEdge v j h).1.1 ∈ Set.range (seg j) ∧ (vEdge v j h).1.2 ∈ Set.range (seg j)
  mem : ∀ j i, edgeSym (blockEdge (seg j) i) ∈ Γ
  cong : ∀ z : Sym2 (Fin n),
    (Finset.univ.filter fun x : (Σ j : Fin (U.card - 1), Fin (len j - 1)) =>
      edgeSym (blockEdge (seg x.1) x.2) = z).card ≤ 2

/-- A nonempty connected edge set has at least two endpoints. -/
theorem connOn_two_le_card {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)} (hU : ConnOn Γ U)
    (hΓ : Γ.Nonempty) : 2 ≤ U.card := by
  obtain ⟨z, hz⟩ := hΓ
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => hU.1 _ hz (by simp [h])
    have hx : x ∈ U := (hU.2.1 x).2 ⟨_, hz, Sym2.mem_mk_left x y⟩
    have hy : y ∈ U := (hU.2.1 y).2 ⟨_, hz, Sym2.mem_mk_right x y⟩
    have : ({x, y} : Finset (Fin n)) ⊆ U := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hxy] at h2

/-- **Listings of connected edge sets exist.** -/
theorem subVPath_exists {Γ : Finset (Sym2 (Fin n))} {U : Finset (Fin n)} (hU : ConnOn Γ U) (h2 : 2 ≤ U.card) :
    Nonempty (SubVPath Γ U) := by
  classical
  let G : SimpleGraph U := SimpleGraph.fromEdgeSet {z | Sym2.map Subtype.val z ∈ Γ}
  have hadj : ∀ a b : U, G.Adj a b ↔ s(a.1, b.1) ∈ Γ ∧ a ≠ b := fun a b => by
    simp [G, SimpleGraph.fromEdgeSet_adj]
  -- connectivity of the induced graph
  have key : ∀ (a b : Fin n), (SimpleGraph.fromEdgeSet (Γ : Set (Sym2 (Fin n)))).Walk a b →
      ∀ (ha : a ∈ U) (hb : b ∈ U), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b w
    induction w with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a c b h p ih =>
      intro ha hb
      rw [SimpleGraph.fromEdgeSet_adj] at h
      have hc : c ∈ U := (hU.2.1 c).2 ⟨_, h.1, Sym2.mem_mk_right a c⟩
      have hG : G.Adj ⟨a, ha⟩ ⟨c, hc⟩ := (hadj _ _).2 ⟨h.1, fun e => h.2 (congrArg Subtype.val e)⟩
      exact hG.reachable.trans (ih hc hb)
  have hne : 0 < U.card := by omega
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 hne
  have hconn : G.Connected := by
    refine (SimpleGraph.connected_iff G).2 ⟨fun a b => ?_, ⟨⟨x0, hx0⟩⟩⟩
    obtain ⟨w⟩ := hU.2.2 a.1 a.2 b.1 b.2
    exact key _ _ w a.2 b.2
  obtain ⟨L, π, hnd, hmem, hπ, hcong⟩ := Rqc.exists_listing_cube (G := G) hconn
  have hlen : L.length = U.card := by
    have h := List.toFinset_card_of_nodup hnd
    rw [show L.toFinset = Finset.univ from Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hmem x),
      Finset.card_univ, Fintype.card_coe] at h
    exact h.symm
  -- the full list: the sites of `U` in the order `L`, then the other sites
  let M : List (Fin n) := L.map Subtype.val ++ (Finset.univ.filter fun x => x ∉ U).toList
  have hMnd : M.Nodup := by
    refine List.nodup_append.2 ⟨hnd.map Subtype.val_injective, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
    rw [Finset.mem_toList, Finset.mem_filter] at hb
    exact hb.2 (hab ▸ a'.2)
  have hMmem : ∀ x, x ∈ M := by
    intro x
    by_cases hx : x ∈ U
    · exact List.mem_append_left _ (List.mem_map.2 ⟨⟨x, hx⟩, hmem _, rfl⟩)
    · exact List.mem_append_right _ (by simp [hx])
  have hMlen : M.length = n := by
    have h := List.toFinset_card_of_nodup hMnd
    rw [show M.toFinset = Finset.univ from Finset.eq_univ_of_forall fun x => List.mem_toFinset.2 (hMmem x),
      Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  let v : Fin n ≃ Fin n := (finCongr hMlen.symm).trans (hMnd.getEquivOfForallMemList M hMmem)
  have hv : ∀ (j : ℕ) (hj : j < n), v ⟨j, hj⟩ = M[j]'(by omega) := fun _ _ => rfl
  have hvL : ∀ (j : ℕ) (hj : j < n) (hjL : j < L.length), v ⟨j, hj⟩ = (L[j]'hjL).1 := by
    intro j hj hjL
    rw [hv]
    simp only [M]
    rw [List.getElem_append_left (by simpa using hjL), List.getElem_map]
  have hj1 : ∀ j : Fin (U.card - 1), j.1 + 1 < L.length := fun j => by have := j.2; omega
  have hcardn : U.card ≤ n := by
    have := Finset.card_le_univ U
    simpa using this
  refine ⟨{
    v := v
    sites := ?_
    len := fun j => (π j).length
    two_le_len := fun j => (hπ j (hj1 j)).2.2.2.1
    len_le_four := fun j => (hπ j (hj1 j)).2.2.2.2.1
    seg := fun j => ⟨fun i => ((π j)[i.1]).1, fun i i' h =>
      Fin.ext (((hπ j (hj1 j)).2.2.1.getElem_inj_iff).1 (Subtype.ext h))⟩
    ends_mem := fun j h => ?_
    mem := fun j i => ?_
    cong := fun z => ?_ }⟩
  · ext x
    rw [mem_pathSitesV_iff]
    constructor
    · rintro ⟨-, hlt⟩
      have e := hvL (v.symm x).1 (v.symm x).2 (by omega)
      rw [Fin.eta, Equiv.apply_symm_apply] at e
      rw [e]
      exact (L[(v.symm x).1]'(by omega)).2
    · intro hx
      obtain ⟨i, hi, hiL⟩ := List.mem_iff_getElem.1 (hmem ⟨x, hx⟩)
      have e : v ⟨i, by omega⟩ = x := by rw [hvL i (by omega) hi, hiL]
      refine ⟨Nat.zero_le _, ?_⟩
      rw [← e, Equiv.symm_apply_apply]
      simp only
      omega
  · obtain ⟨h1, h2, -⟩ := hπ j (hj1 j)
    rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at h1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at h2
    obtain ⟨h1', e1⟩ := h1
    obtain ⟨h2', e2⟩ := h2
    refine ⟨⟨⟨0, h1'⟩, ?_⟩, ⟨⟨(π j).length - 1, h2'⟩, ?_⟩⟩
    · show ((π j)[0]).1 = v ⟨j.1, _⟩
      rw [hvL j.1 _ (by omega), e1]
    · show ((π j)[(π j).length - 1]).1 = v ⟨j.1 + 1, _⟩
      rw [hvL (j.1 + 1) _ (hj1 j), e2]
  · have hc := List.isChain_iff_getElem.1 (hπ j (hj1 j)).2.2.2.2.2 i.1 (by have := i.2; omega)
    exact ((hadj _ _).1 hc).1
  · -- each step is the image of a step of `π`; count the latter
    set g : (Σ j : Fin (U.card - 1), Fin ((π j).length - 1)) → Sym2 U := fun x =>
      s((π x.1)[x.2.1]'(by have := x.2.2; omega), (π x.1)[x.2.1 + 1]'(by have := x.2.2; omega)) with hg
    have hfg : ∀ x : (Σ j : Fin (U.card - 1), Fin ((π j).length - 1)),
        edgeSym (blockEdge (⟨fun i => ((π x.1)[i.1]).1, fun i i' h =>
          Fin.ext (((hπ x.1 (hj1 x.1)).2.2.1.getElem_inj_iff).1 (Subtype.ext h))⟩ :
            Fin ((π x.1).length) ↪ Fin n) x.2) = Sym2.map Subtype.val (g x) := fun x => rfl
    by_cases hz : ∃ z' : Sym2 U, Sym2.map Subtype.val z' = z
    · obtain ⟨z', rfl⟩ := hz
      calc _ ≤ (Finset.univ.filter fun x : (Σ j : Fin (U.card - 1), Fin ((π j).length - 1)) =>
              g x = z').card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [hfg] at hx
            exact Sym2.map.injective Subtype.val_injective hx
        _ = ∑ j : Fin (U.card - 1), (Rqc.listEdges (π j)).count z' := by
            simp_rw [Rqc.count_listEdges_eq_card]
            rw [← Finset.card_sigma]
            congr 1
            ext x
            simp [hg]
        _ ≤ 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun j => (Rqc.listEdges (π j)).count z') (U.card - 1)]
            have := hcong z'
            rw [hlen] at this
            omega
    · simp only [not_exists] at hz
      refine le_trans (le_of_eq ?_) (Nat.zero_le 2)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hz _ ((hfg x).symm.trans hx)

end StrongKDesign
