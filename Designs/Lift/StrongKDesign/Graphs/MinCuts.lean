import StrongKDesign.RandomEdge.GraphPacking
import StrongKDesign.RandomEdge.MatchedLog.Statement

/-!
# Smallest edge cuts of a graph

`G` is a graph on `n` sites, `bd G S` the set of its edges between `S` and the complement of `S`, and `IsMinCut G c`
says that `c` is the number of edges of a smallest cut (`StrongKDesign/RandomEdge/MatchedLog/Statement.lean`).

## Main results

* `me_isEdgeConnected`: if every cut has at least `c` edges, then `G` is `c`-edge-connected.
* `me_exists_minCut`: every graph on at least two sites has a smallest cut.
* `me_card_bd_compl`: a cut and its complement have the same number of edges.
* `IsMinCut.bounds`: `1 ≤ c`, `c ≤ E` and `c ≤ n` for a connected graph with `E` edges.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

section Cuts

variable {n : ℕ} {h : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- If every cut has at least `c` edges, then `G` is `c`-edge-connected. -/
theorem me_isEdgeConnected {c : ℕ}
    (hc : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → c ≤ (SetChain.bd G S).card) :
    G.IsEdgeConnected c := by
  classical
  intro u v s hs
  by_contra hr
  set S : Finset (Fin n) := Finset.univ.filter fun x => (G.deleteEdges s).Reachable u x with hS
  have hu : u ∈ S := by simp [hS]
  have hv : v ∉ S := by simpa [hS] using hr
  have h1 := hc S ⟨u, hu⟩ fun h => hv (h ▸ Finset.mem_univ v)
  have hinj : Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (SetChain.bd G S) := by
    intro p hp p' hp' hpp
    obtain ⟨a1, -, -⟩ := SetChain.mem_bd.1 (Finset.mem_coe.1 hp)
    obtain ⟨-, b2, -⟩ := SetChain.mem_bd.1 (Finset.mem_coe.1 hp')
    rcases Sym2.eq_iff.1 hpp with ⟨e1, e2⟩ | ⟨e1, -⟩
    · exact Prod.ext e1 e2
    · exact absurd (e1 ▸ a1) b2
  have hsub : (((SetChain.bd G S).image fun p => s(p.1, p.2) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ s := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    obtain ⟨a1, a2, a3⟩ := SetChain.mem_bd.1 hp
    by_contra hne
    have hadj : (G.deleteEdges s).Adj p.1 p.2 := SimpleGraph.deleteEdges_adj.2 ⟨a3, hne⟩
    have a1' : (G.deleteEdges s).Reachable u p.1 := (Finset.mem_filter.1 a1).2
    exact a2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, a1'.trans hadj.reachable⟩)
  have h2 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at h2
  have h3 : ((SetChain.bd G S).card : ℕ∞) < c := h2.trans_lt hs
  exact absurd (by exact_mod_cast h3 : (SetChain.bd G S).card < c) (by omega)

/-- Every graph on at least two sites has a smallest cut. -/
theorem me_exists_minCut (hn : 2 ≤ n) : ∃ c, IsMinCut G c := by
  classical
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ
  have hF : F.Nonempty := by
    refine ⟨{⟨0, by omega⟩}, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun h => ?_⟩⟩
    have := congrArg Finset.card h
    simp at this
    omega
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image F (fun S => (SetChain.bd G S).card) hF
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hS
  exact ⟨(SetChain.bd G S).card, me_isEdgeConnected fun S' h1' h2' =>
    hmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1', h2'⟩), S, h1, h2, rfl⟩

/-- A cut and its complement have the same number of edges. -/
theorem me_card_bd_compl (S : Finset (Fin n)) : (SetChain.bd G Sᶜ).card = (SetChain.bd G S).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨a1, a2, a3⟩ := SetChain.mem_bd.1 hp
    exact SetChain.mem_bd.2 ⟨by simpa using a2, by simpa using a1, a3.symm⟩
  · intro p _ p' _ hpp
    simp only [Prod.mk.injEq] at hpp
    exact Prod.ext hpp.2 hpp.1
  · intro p hp
    obtain ⟨a1, a2, a3⟩ := SetChain.mem_bd.1 hp
    exact ⟨(p.2, p.1), SetChain.mem_bd.2 ⟨by simpa using a2, by simpa using a1, a3.symm⟩, rfl⟩

end Cuts

section Bounds

variable {n : ℕ}

theorem IsMinCut.bounds {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ} (hconn : G.Connected)
    (h : IsMinCut G c) : 1 ≤ c ∧ c ≤ reE G ∧ c ≤ n := by
  classical
  obtain ⟨hc, A, hA, hA', hcard⟩ := h
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra h
    push Not at h
    exact hA' (Finset.eq_univ_of_forall h)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p⟩ := hconn.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑A : Set (Fin n)) (by simpa using hu) (by simpa using hv)
    rw [← hcard, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨(d.fst, d.snd), by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      exact ⟨⟨by simpa using hd1, by simpa using hd2⟩, d.adj⟩⟩
  · rw [← hcard]
    have hne : ∀ p ∈ (A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2), p.1 ≠ p.2 := fun p hp =>
      (Finset.mem_filter.mp hp).2.ne
    refine Finset.card_le_card_of_injOn
      (fun p => if h : p.1 < p.2 then ⟨(p.1, p.2), h.ne⟩ else
        if h' : p.2 < p.1 then ⟨(p.2, p.1), h'.ne⟩ else ⟨(u, v), fun e : u = v => hv (e ▸ hu)⟩) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_coe.mp hp
      have hadj := (Finset.mem_filter.mp hp').2
      rcases lt_or_gt_of_ne (hne p hp') with h | h
      · simp [reEdges, h, hadj]
      · simp [reEdges, h, h.not_gt, hadj.symm]
    · intro p hp p' hp' hpp
      have m := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have m' := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      have a := Finset.mem_product.mp m.1
      have a' := Finset.mem_product.mp m'.1
      rcases lt_or_gt_of_ne (hne p (Finset.mem_coe.mp hp)) with h | h <;>
        rcases lt_or_gt_of_ne (hne p' (Finset.mem_coe.mp hp')) with h' | h'
      · simp only [h, h', ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact Prod.ext hpp.1 hpp.2
      · simp only [h, h', h'.not_gt, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact absurd (hpp.1 ▸ a.1) (Finset.mem_compl.mp a'.2)
      · simp only [h, h', h.not_gt, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact absurd (hpp.1 ▸ a'.1) (Finset.mem_compl.mp a.2)
      · simp only [h, h', h.not_gt, h'.not_gt, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at hpp
        exact Prod.ext hpp.2 hpp.1
  · have hne : ({u} : Finset (Fin n)) ≠ Finset.univ := by
      intro h
      have := Finset.mem_univ v
      rw [← h, Finset.mem_singleton] at this
      exact hv (this ▸ hu)
    refine (card_bd_ge_of_isEdgeConnected hc (Finset.singleton_nonempty u) hne).trans ?_
    unfold SetChain.bd
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact (Finset.card_le_univ _).trans (by simp)

end Bounds

end StrongKDesign

end
