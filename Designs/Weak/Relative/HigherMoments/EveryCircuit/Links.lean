import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.HigherMoments.EveryCircuit.Frontier

/-!
# The links of a window

For every window `W` and every partition `P` of the sites into blocks this file finds links that connect all blocks, in
at most five classes, and for each class a reading of the window that finishes all threads with a bounded number of
events for each block. No operator occurs.

## Main definitions and results

* `linkFamily_of_linkEnds`: links with all sites in different blocks that connect all sites are a `LinkFamily`.
* **`exists_links`**: the statement for a window. All constants are explicit: 5 classes, 24 events and sites for each
  block.

**Proof of `exists_links`.** Take `O` as one block. The sites `Z` that `exists_frontier` gives are side sites of this
block (`SideLinks`): the links are those between the block and the partner of `z₁`, between the partners of `z₁` and
`z₂`, and so on, with two classes in turn. The number of events is at most 16, and the number of sites at most 5,
for each other block.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## From the rest of a window to a window -/

/-- Links whose sites are all in different blocks, and which connect all sites with the blocks, are a `LinkFamily`. -/
theorem linkFamily_of_linkEnds {P : List (Finset (Fin n))} (hP : ValidP P) {Λ : Fin 5 → List (Edge n)} {o : Fin n}
    (h : ∀ c, (linkEnds (Λ c)).Pairwise fun x y => ¬ SameBlock P x y)
    (ho : ∀ x, Relation.ReflTransGen (Linked P Λ) x o) : LinkFamily P (List.ofFn Λ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc l hl B hB hl'
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hc
    exact List.rel_of_pairwise_cons ((List.pairwise_flatMap.1 (h c)).1 l hl) (List.mem_singleton_self _)
      ⟨B, hB, hl'.1, hl'.2⟩
  · intro c hc
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hc
    refine (List.pairwise_flatMap.1 (h c)).2.imp fun {l l'} hll B hB ⟨h1, h2⟩ => ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hll l.1.1 (by simp) l'.1.1 (by simp) ⟨B, hB, h1, h2⟩
    · exact hll l.1.1 (by simp) l'.1.2 (by simp) ⟨B, hB, h1, h2⟩
    · exact hll l.1.2 (by simp) l'.1.1 (by simp) ⟨B, hB, h1, h2⟩
    · exact hll l.1.2 (by simp) l'.1.2 (by simp) ⟨B, hB, h1, h2⟩
  · intro A hA B hB ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : Relation.ReflTransGen (Linked P Λ) x y :=
      (ho x).trans (linked_path_symm (ho y))
    clear ho
    induction hxy generalizing B with
    | refl => rw [hP.eq_of_mem hA hB hx hy]
    | @tail v w _ hvw ih =>
      rcases hvw with ⟨C, hC, hv, hw⟩ | ⟨c, l, hl, hvw⟩
      · obtain rfl := hP.eq_of_mem hC hB hw hy
        exact ih C hC hv
      · obtain ⟨C, hC, hv⟩ := hP.2 v
        refine (ih C hC hv).tail ⟨hC, hB, Λ c, List.mem_ofFn.2 ⟨c, rfl⟩, l, hl, ?_⟩
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hv, hy⟩
        · exact Or.inr ⟨hv, hy⟩

/-- All sites are connected by the gates of a window. -/
theorem adjacent_path_of_isWindow {W : List (Edge n)} (hW : IsWindow W) (P : List (Finset (Fin n))) (x y : Fin n) :
    Relation.ReflTransGen (Adjacent P W) x y := by
  have h := (SimpleGraph.reachable_iff_reflTransGen x y).1 (hW.preconnected x y)
  induction h with
  | refl => exact .refl
  | @tail v w _ hvw ih =>
    obtain ⟨⟨e, he, hvw⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hvw
    refine ih.tail (Or.inr ⟨e, he, ?_⟩)
    exact Sym2.eq_iff.1 hvw

/-- **The links of a window.** For every window and every partition there are links in at most five classes that connect
all blocks. For each class the window can be reordered and read such that all threads of the class are finished, and the
number of events and the number of sites of the threads are together at most 24 for each block. -/
theorem exists_links {W : List (Edge n)} (hW : IsWindow W) {P : List (Finset (Fin n))} (hP : ValidP P) :
    ∃ Λ : List (List (Edge n)), Λ.length ≤ 5 ∧ LinkFamily P Λ ∧ ∀ c ∈ Λ, ∃ W' T k f, Reorder W W' ∧ IsStart P c T ∧
      Run ⟨T, none, none⟩ W' k ⟨[], none, f⟩ ∧ k + (threadSites T).length ≤ 24 * nBlocks P := by
  obtain ⟨o⟩ := hW.nonempty
  obtain ⟨O, hO, ho⟩ := hP.2 o
  have hOB : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O := fun B hB => by
    rcases eq_or_ne B O with rfl | hBO
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr (hP.disjoint_of_ne hB hO hBO)
  obtain ⟨W', Z, hWW, hZ, hZO, hF⟩ := exists_frontier P hP W O hOB fun x => ⟨o, ho, adjacent_path_of_isWindow hW P x o⟩
  obtain ⟨b, Λ, T, F⟩ := hF (fun _ => (0, 1)) fun _ => by decide
  have hsame : ∀ {x y : Fin n}, x ∈ O → SameBlock P x y → y ∈ O := fun {x y} hx ⟨B, hB, hxB, hyB⟩ =>
    hP.eq_of_mem hB hO hxB hx ▸ hyB
  have hself : ∀ x : Fin n, SameBlock P x x := fun x => (hP.2 x).imp fun B hB => ⟨hB.1, hB.2, hB.2⟩
  have hZc : ∀ c : Fin 5, c = 0 ∨ c = 1 → (Z.filter fun _ => decide (c = 0 ∨ c = 1)) = Z := fun c hc =>
    List.filter_eq_self.2 fun _ _ => decide_eq_true hc
  have hbb : Z.Pairwise fun x y => b x ≠ b y := by
    have h1 := (List.pairwise_append.1 (F.separated 0)).2.1
    rw [hZc 0 (Or.inl rfl), List.pairwise_map] at h1
    refine h1.imp ?_
    intro x y hxy hb
    exact hxy (hb ▸ hself (b x))
  obtain ⟨L, D, Q, h, hends, hcon⟩ := exists_sideLinks (pr := fun _ => (0, 1)) (a := 1) (a' := 0) hO Z (by decide)
    (fun _ _ => Or.inr rfl) (fun _ _ => Or.inl rfl) hZ (fun z hz => (hZO z hz).1) F.partner hbb
  have hclasses : ∀ c, ∀ x ∈ D c, c = 0 ∨ c = 1 := fun c => (h.waiting c).mem_class
  have hsites : ∀ c, (threadSites (Q c)).Perm (D c ++ (D c).map b) := fun c => (h.waiting c).sites_perm
  have hD : ∀ c, (D c).Sublist (Z.filter fun _ => decide (c = 0 ∨ c = 1)) := fun c => by
    rcases h1 : D c with _ | ⟨x, r⟩
    · exact List.nil_sublist _
    · rw [hZc c (hclasses c x (h1 ▸ List.mem_cons_self)), ← h1]
      exact h.sublist c
  have hDZ : ∀ c, ∀ x ∈ D c, x ∈ Z := fun c x hx => (h.sublist c).subset hx
  have hΛO : ∀ c, ∀ x ∈ linkEnds (Λ c), x ∉ O := fun c x hx =>
    F.new c x (mem_threadSites_of_mem_linkEnds (F.start c).1 hx)
  -- the sites of all links of a class are in different blocks
  have hsep : ∀ c, (linkEnds (Λ c ++ L c)).Pairwise fun x y => ¬ SameBlock P x y := fun c => by
    have h1 : (linkEnds (Λ c) ++ (D c).map b).Pairwise fun x y => ¬ SameBlock P x y :=
      (F.separated c).sublist ((List.Sublist.refl _).append ((hD c).map b))
    have h2 : linkEnds (Λ c ++ L c) = linkEnds (Λ c) ++ linkEnds (L c) := List.flatMap_append
    rw [h2]
    rcases hends c with h3 | ⟨-, z, hz, h3⟩
    · rwa [h3]
    · have hzO := (hZO z hz).1
      obtain ⟨h4, h5, h6⟩ := List.pairwise_append.1 h1
      rw [h3]
      refine List.pairwise_append.2 ⟨h4, List.pairwise_cons.2 ⟨?_, h5⟩, ?_⟩
      · intro y hy hzy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact F.partner x (hDZ c x hx) (hsame hzO hzy)
      · intro x hx y hy hxy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hΛO c x hx (hsame hzO hxy.swap)
        · exact h6 x hx y hy hxy
  -- all sites are connected with `o`
  have hall : ∀ x, Relation.ReflTransGen (Linked P fun c => Λ c ++ L c) x o := fun x => by
    by_cases hx : x ∈ O
    · exact .single (Or.inl ⟨O, hO, hx, ho⟩)
    · obtain ⟨z, hz, hxz⟩ := F.connected x hx
      obtain ⟨o', ho', hzo⟩ := hcon z hz
      exact ((linked_path_mono (fun c l hl => List.mem_append_left _ hl) hxz).trans
        (linked_path_mono (fun c l hl => List.mem_append_right _ hl) hzo)).tail (Or.inl ⟨O, hO, ho', ho⟩)
  refine ⟨List.ofFn fun c => Λ c ++ L c, by simp, linkFamily_of_linkEnds hP hsep hall, ?_⟩
  intro c' hc'
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hc'
  have hDn : (D c).Nodup := (h.sublist c).nodup hZ
  obtain ⟨k, f, hk, hrun⟩ := F.run c (D c) (Q c) hDn (hDZ c) (h.waiting c) none
  have hT : threadSites (T c ++ Q c) = threadSites (T c) ++ threadSites (Q c) := List.flatMap_append
  refine ⟨W', T c ++ Q c, k, f, hWW, ⟨List.rel_append (F.start c).1 (h.start c), ?_⟩, hrun, ?_⟩
  · have hbD : ((D c).map b).Nodup := List.pairwise_map.2 (hbb.sublist (h.sublist c))
    have hQ : (threadSites (Q c)).Nodup := (hsites c).nodup_iff.2 (List.nodup_append.2 ⟨hDn, hbD,
      fun x hx y hy hxy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact F.partner z (hDZ c z hz) (hxy ▸ (hZO x (hDZ c x hx)).1)⟩)
    rw [hT]
    refine List.nodup_append.2 ⟨(F.start c).2, hQ, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_append.1 ((hsites c).mem_iff.1 hy) with h1 | h1
    · exact F.new c x hx (hZO x (hDZ c x h1)).1
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
      exact F.fresh c z (hDZ c z hz) (hclasses c z hz) hx
  · have h1 := F.size c
    have h2 : (threadSites (Q c)).length = (D c).length + (D c).length := by
      rw [(hsites c).length_eq, List.length_append, List.length_map]
    have h3 := (h.sublist c).length_le
    have h4 : newBlocks P O ≤ nBlocks P := List.countP_mono_left fun B _ hB => by
      simp only [decide_eq_true_eq] at hB ⊢
      rintro rfl
      exact hB (Finset.empty_subset _)
    rw [hT, List.length_append, h2]
    omega

end StrongKDesign

end
