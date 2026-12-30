import Designs.Weak.Relative.HigherMoments.EveryCircuit.SideLinks
import Designs.Weak.Relative.HigherMoments.EveryCircuit.TourThreads

/-!
# One stage in the search for links

Let `O` be the union of the blocks that are already joined, `p` the gates that are read next, and `O'` the union of `O`
and of all blocks that `p` touches. Suppose that the rest of the window provides links and readings for `O'`
(`Frontier`). This file adds the links of the stage `p`, and shows that together they are what is needed for `O`.

The sites at which threads wait for the rest are of three kinds: sites touched by `p` (`exitSites`), untouched sites of
new blocks (`newSites`), and untouched sites in `O` (`oldSites`). The links of the stage are those between neighbours in
the tour through one touched site `a` of each new block and through the exit sites, and those at the untouched sites
of the block of `a` (`SideLinks`). For the latter the first class is the one that the tour does not use at `a`.

## Main definitions and results

* `Stage`: all choices for a stage and what is known about them.
* **`Stage.frontier`**: the statement for `O`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Lists -/

/-- A symmetric relation between all pairs of a list, in every order. -/
theorem rel_of_pairwise {α : Type*} {R : α → α → Prop} (hR : ∀ {x y}, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => (List.not_mem_nil ha).elim
  | x :: l, h, a, ha, b, hb, hab => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact (hab rfl).elim
    · exact h1 b hb'
    · exact hR (h1 a ha')
    · exact rel_of_pairwise hR h2 a ha' b hb' hab

/-! ## The three kinds of sites -/

open Classical in
/-- The sites of the list in `O` that `p` does not touch. -/
def oldSites (O : Finset (Fin n)) (p : List (Edge n)) (Z : List (Fin n)) : List (Fin n) :=
  Z.filter fun z => decide (z ∈ O ∧ ¬ Touched p z)

open Classical in
/-- The sites of the list that `p` touches. -/
def exitSites (p : List (Edge n)) (Z : List (Fin n)) : List (Fin n) := Z.filter fun z => decide (Touched p z)

open Classical in
/-- The sites of the list outside `O` that `p` does not touch. -/
def newSites (O : Finset (Fin n)) (p : List (Edge n)) (Z : List (Fin n)) : List (Fin n) :=
  Z.filter fun z => decide (z ∉ O ∧ ¬ Touched p z)

open Classical in
/-- The sites among `newSites` in the block of `a`. -/
def sideSites (P : List (Finset (Fin n))) (O : Finset (Fin n)) (p : List (Edge n)) (Z : List (Fin n)) (a : Fin n) :
    List (Fin n) := (newSites O p Z).filter fun z => decide (SameBlock P a z)

section Sites

variable {P : List (Finset (Fin n))} {O : Finset (Fin n)} {p : List (Edge n)} {Z : List (Fin n)} {z a : Fin n}

theorem mem_oldSites : z ∈ oldSites O p Z ↔ z ∈ Z ∧ z ∈ O ∧ ¬ Touched p z := by simp [oldSites]

theorem mem_exitSites : z ∈ exitSites p Z ↔ z ∈ Z ∧ Touched p z := by simp [exitSites]

theorem mem_newSites : z ∈ newSites O p Z ↔ z ∈ Z ∧ z ∉ O ∧ ¬ Touched p z := by simp [newSites]

theorem mem_sideSites : z ∈ sideSites P O p Z a ↔ (z ∈ Z ∧ z ∉ O ∧ ¬ Touched p z) ∧ SameBlock P a z := by
  simp [sideSites, mem_newSites]

theorem oldSites_nodup (h : Z.Nodup) : (oldSites O p Z).Nodup := h.filter _

theorem exitSites_nodup (h : Z.Nodup) : (exitSites p Z).Nodup := h.filter _

theorem sideSites_nodup (h : Z.Nodup) : (sideSites P O p Z a).Nodup := (h.filter _).filter _

theorem length_sites (O : Finset (Fin n)) (p : List (Edge n)) : ∀ Z : List (Fin n),
    (oldSites O p Z).length + (exitSites p Z).length + (newSites O p Z).length = Z.length
  | [] => rfl
  | z :: Z => by
    have h := length_sites O p Z
    simp only [oldSites, exitSites, newSites] at h ⊢
    by_cases h1 : Touched p z
    · simp only [List.filter_cons, h1, not_true_eq_false, and_false, decide_false, decide_true, ite_true,
        Bool.false_eq_true, ite_false, List.length_cons]
      omega
    · by_cases h2 : z ∈ O
      · simp only [List.filter_cons, h1, h2, not_true_eq_false, not_false_eq_true, and_true, decide_false,
          decide_true, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · simp only [List.filter_cons, h1, h2, not_false_eq_true, and_true, decide_false,
          decide_true, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        omega

end Sites

/-! ## A stage -/

/-- **A stage.** `u` is a site of `O`, `v` a new site on a gate with it, `A` contains one touched site of each touched
new block, `Z'` are the sites that wait for the rest of the window, `w` is the tour with its classes. The primed
letters belong to the rest of the window. The classes of `u` are not used in this stage. -/
structure Stage (P : List (Finset (Fin n))) (O O' : Finset (Fin n)) (p W'' : List (Edge n)) (u v : Fin n)
    (A Z' : List (Fin n)) (pr pr' : Fin n → Fin 5 × Fin 5) (b' : Fin n → Fin n) (cl : Fin n → Fin 5)
    (w : List (Fin 5 × (Fin n ⊕ Fin n))) (Λ' : Fin 5 → List (Edge n)) (T' : Fin 5 → List (Thread n))
    (L : Fin 5 → List (Edge n)) (D E : Fin 5 → List (Fin n)) (Q : Fin 5 → List (Thread n)) : Prop where
  valid : ValidP P
  sub : O ⊆ O'
  closed : ∀ x y, SameBlock P x y → x ∈ O' → y ∈ O'
  touched : ∀ x, Touched p x → x ∈ O'
  u_old : u ∈ O
  v_mem : v ∈ A
  new : ∀ a ∈ A, a ∉ O ∧ Touched p a
  sep : A.Pairwise fun x y => ¬ SameBlock P x y
  cover : ∀ x ∈ O', x ∉ O → ∃ a ∈ A, SameBlock P x a
  count : newBlocks P O' + A.length ≤ newBlocks P O
  nodup : Z'.Nodup
  waits : ∀ z ∈ Z', z ∈ O' ∧ z ≠ u
  old_class : ∀ z ∈ Z', z ∈ O → ¬ Touched p z → pr' z = pr z
  new_class : ∀ z ∈ Z', ¬ (z ∈ O ∧ ¬ Touched p z) → ∀ c, c = (pr' z).1 ∨ c = (pr' z).2 → ¬ (c = (pr u).1 ∨ c = (pr u).2)
  tour_nodup : ∀ c, (used c w).Nodup
  tour_class : ∀ i ∈ w, ¬ (i.1 = (pr u).1 ∨ i.1 = (pr u).2)
  entry : ∀ c a, Sum.inl a ∈ used c w → a ∈ A ∧ c ≠ cl a
  exit : ∀ c z, Sum.inr z ∈ used c w → z ∈ Z' ∧ Touched p z ∧ (c = (pr' z).1 ∨ c = (pr' z).2)
  end_class : ∀ a ∈ A, ¬ (cl a = (pr u).1 ∨ cl a = (pr u).2)
  all_entries : ∀ a ∈ A, ∃ i ∈ w, i.2 = Sum.inl a
  all_exits : ∀ z ∈ Z', Touched p z → ∃ i ∈ w, i.2 = Sum.inr z
  rest : Frontier P O' W'' Z' pr' b' Λ' T'
  side : SideLinksAll P pr' b' A (sideSites P O p Z') cl L D E Q

namespace Stage

variable {P : List (Finset (Fin n))} {O O' : Finset (Fin n)} {p W'' : List (Edge n)} {u v : Fin n}
  {A Z' : List (Fin n)} {pr pr' : Fin n → Fin 5 × Fin 5} {b' : Fin n → Fin n} {cl : Fin n → Fin 5}
  {w : List (Fin 5 × (Fin n ⊕ Fin n))} {Λ' : Fin 5 → List (Edge n)} {T' : Fin 5 → List (Thread n)}
  {L : Fin 5 → List (Edge n)} {D E : Fin 5 → List (Fin n)} {Q : Fin 5 → List (Thread n)}

/-- All sites of the class `c` at which threads of this stage wait for the rest. -/
def waitAt (w : List (Fin 5 × (Fin n ⊕ Fin n))) (D : Fin 5 → List (Fin n)) (c : Fin 5) : List (Fin n) :=
  D c ++ exits (used c w)

section Facts

variable (h : Stage P O O' p W'' u v A Z' pr pr' b' cl w Λ' T' L D E Q)
include h

theorem same_ne {x y : Fin n} (hx : x ∈ O') (hy : y ∉ O') : ¬ SameBlock P x y := fun hxy => hy (h.closed x y hxy hx)

theorem mem_D {c : Fin 5} {z : Fin n} (hz : z ∈ D c) :
    z ∈ Z' ∧ z ∉ O ∧ ¬ Touched p z ∧ (c = (pr' z).1 ∨ c = (pr' z).2) := by
  obtain ⟨a, -, ha⟩ := h.side.mem c z hz
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_sideSites.1 ha
  exact ⟨h1, h2, h3, (h.side.waiting c).mem_class z hz⟩

theorem mem_waitAt {c : Fin 5} {z : Fin n} (hz : z ∈ waitAt w D c) :
    z ∈ Z' ∧ ¬ (z ∈ O ∧ ¬ Touched p z) ∧ (c = (pr' z).1 ∨ c = (pr' z).2) := by
  rcases List.mem_append.1 hz with h1 | h1
  · obtain ⟨h2, h3, -, h4⟩ := h.mem_D h1
    exact ⟨h2, fun h5 => h3 h5.1, h4⟩
  · obtain ⟨h2, h3, h4⟩ := h.exit c z (mem_exits.1 h1)
    exact ⟨h2, fun h5 => h5.2 h3, h4⟩

theorem waitAt_nodup (c : Fin 5) : (waitAt w D c).Nodup :=
  List.nodup_append.2 ⟨h.side.nodup c, exits_nodup (h.tour_nodup c), fun x hx y hy hxy => by
    subst hxy
    exact (h.mem_D hx).2.2.1 (h.exit c x (mem_exits.1 hy)).2.1⟩

/-- In a class of `u` this stage has no thread. -/
theorem D_eq_nil {c : Fin 5} (hc : c = (pr u).1 ∨ c = (pr u).2) : D c = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun z hz => ?_
  obtain ⟨h1, h2, h3⟩ := h.mem_waitAt (List.mem_append_left (exits (used c w)) hz)
  exact h.new_class z h1 h2 c h3 hc

theorem ne_class {c : Fin 5} (hc : c = (pr u).1 ∨ c = (pr u).2) : ∀ i ∈ w, i.1 ≠ c := by
  rintro i hi rfl
  exact h.tour_class i hi hc

/-- The partners of waiting sites of one class are in different blocks, also from the ends of the later links. -/
theorem partners (c : Fin 5) {Y : List (Fin n)} (hY : Y.Nodup)
    (hY' : ∀ z ∈ Y, z ∈ Z' ∧ (c = (pr' z).1 ∨ c = (pr' z).2)) :
    (linkEnds (Λ' c) ++ Y.map b').Pairwise fun x y => ¬ SameBlock P x y := by
  have h1 : (linkEnds (Λ' c) ++ (Z'.filter fun z => decide (c = (pr' z).1 ∨ c = (pr' z).2)).map b').Pairwise
      fun x y => ¬ SameBlock P x y := h.rest.separated c
  obtain ⟨Y', h2, h3⟩ := List.subperm_of_subset hY fun z hz =>
    List.mem_filter.2 ⟨(hY' z hz).1, decide_eq_true (hY' z hz).2⟩
  exact (((List.Perm.refl _).append (h2.map b')).pairwise_iff fun {x y} (hxy : ¬ SameBlock P x y) h' => hxy h'.symm).1
    (h1.sublist ((List.Sublist.refl _).append (h3.map b')))

theorem partners_nodup (c : Fin 5) : ((waitAt w D c).map b').Nodup :=
  (List.pairwise_append.1 (h.partners c (h.waitAt_nodup c) fun _ hz =>
    ⟨(h.mem_waitAt hz).1, (h.mem_waitAt hz).2.2⟩)).2.1.imp fun {x y} (hxy : ¬ SameBlock P x y) (h' : x = y) =>
      hxy (h' ▸ .refl h.valid x)

theorem partner_ne {c : Fin 5} {z z' : Fin n} (hz : z ∈ Z') (hzc : c = (pr' z).1 ∨ c = (pr' z).2) (hz' : z' ∈ Z')
    (hzc' : c = (pr' z').1 ∨ c = (pr' z').2) (hne : z ≠ z') : b' z ≠ b' z' := fun h' => by
  have h1 := (List.pairwise_append.1 (h.partners c (Y := [z, z']) (by simp [hne]) (by simp [hz, hz', hzc, hzc']))).2.1
  refine (List.pairwise_cons.1 h1).1 (b' z') (List.mem_singleton_self _) ?_
  rw [h']
  exact .refl h.valid _

theorem mem_entries_used {c : Fin 5} {a : Fin n} (ha : a ∈ entries (used c w)) : a ∈ A ∧ c ≠ cl a :=
  h.entry c a (mem_entries.1 ha)

theorem new_mem {a : Fin n} (ha : a ∈ A) : a ∈ O' := h.touched a (h.new a ha).2

/-- The sites of the tour in one class are different. -/
theorem tourSites_nodup (c : Fin 5) : ((used c w).map (tourSite b')).Nodup := by
  refine (tourSite_perm b' (used c w)).nodup_iff.2 (List.nodup_append.2 ⟨entries_nodup (h.tour_nodup c), ?_, ?_⟩)
  · exact (h.partners_nodup c).sublist ((List.sublist_append_right _ _).map b')
  · intro x hx y hy hxy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact h.rest.partner z (h.exit c z (mem_exits.1 hz)).1 (hxy ▸ h.new_mem (h.mem_entries_used hx).1)

/-- All sites of the threads of this stage. -/
theorem sites_perm (c : Fin 5) : (threadSites (Q c ++ atLevel 0 (tourIn (bareStation b') c w))).Perm
    ((waitAt w D c).map b' ++ (D c ++ entries (used c w))) := by
  rw [threadSites_append, threadSites_tourIn]
  refine ((h.side.waiting c).sites_perm.append (tourSite_perm b' (used c w))).trans (List.perm_iff_count.2 fun x => ?_)
  simp only [waitAt, List.map_append, List.count_append]
  omega

theorem mem_sites {c : Fin 5} {x : Fin n} (hx : x ∈ threadSites (Q c ++ atLevel 0 (tourIn (bareStation b') c w))) :
    (∃ z ∈ waitAt w D c, x = b' z) ∨ x ∈ D c ∨ x ∈ entries (used c w) := by
  rcases List.mem_append.1 ((h.sites_perm c).mem_iff.1 hx) with h1 | h1
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
    exact Or.inl ⟨z, hz, rfl⟩
  · exact Or.inr (List.mem_append.1 h1)

/-! ## The properties of the threads -/

theorem start {TL : Fin 5 → List (Edge n)}
    (hTL : ∀ c, List.Forall₂ (StartsAs P) (TL c) (atLevel 0 (tourIn (bareStation b') c w))) (c : Fin 5) :
    IsStart P (Λ' c ++ (L c ++ TL c)) (T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w))) := by
  refine ⟨List.rel_append (h.rest.start c).1 (List.rel_append (h.side.start c) (hTL c)), ?_⟩
  rw [threadSites_append]
  refine List.nodup_append.2 ⟨(h.rest.start c).2, (h.sites_perm c).nodup_iff.2 (List.nodup_append.2
    ⟨h.partners_nodup c, List.nodup_append.2 ⟨h.side.nodup c, entries_nodup (h.tour_nodup c), ?_⟩, ?_⟩), ?_⟩
  · intro x hx y hy hxy
    subst hxy
    exact (h.mem_D hx).2.2.1 (h.new x (h.mem_entries_used hy).1).2
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    refine h.rest.partner z (h.mem_waitAt hz).1 ?_
    rcases List.mem_append.1 hy with h1 | h1
    · exact (h.waits _ (h.mem_D h1).1).1
    · exact h.new_mem (h.mem_entries_used h1).1
  · intro x hx y hy hxy
    subst hxy
    have h0 := h.rest.new c x hx
    rcases h.mem_sites hy with ⟨z, hz, rfl⟩ | h1 | h1
    · exact h.rest.fresh c z (h.mem_waitAt hz).1 (h.mem_waitAt hz).2.2 hx
    · exact h0 (h.waits _ (h.mem_D h1).1).1
    · exact h0 (h.new_mem (h.mem_entries_used h1).1)

theorem new_sites (c : Fin 5) :
    ∀ x ∈ threadSites (T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w))), x ∉ O := by
  intro x hx hxO
  rw [threadSites_append] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h.rest.new c x hx (h.sub hxO)
  · rcases h.mem_sites hx with ⟨z, hz, rfl⟩ | h1 | h1
    · exact h.rest.partner z (h.mem_waitAt hz).1 (h.sub hxO)
    · exact (h.mem_D h1).2.1 hxO
    · exact (h.new x (h.mem_entries_used h1).1).1 hxO

theorem update_old {z : Fin n} (hz : z ∈ oldSites O p Z') : Function.update b' u v z = b' z :=
  Function.update_of_ne (h.waits z (mem_oldSites.1 hz).1).2 _ _

theorem partner_new : ∀ z ∈ u :: oldSites O p Z', Function.update b' u v z ∉ O := by
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · rw [Function.update_self]
    exact (h.new v h.v_mem).1
  · rw [h.update_old hz]
    exact fun h1 => h.rest.partner z (mem_oldSites.1 hz).1 (h.sub h1)

theorem fresh (c : Fin 5) : ∀ z ∈ u :: oldSites O p Z', c = (pr z).1 ∨ c = (pr z).2 →
    Function.update b' u v z ∉ threadSites (T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w))) := by
  intro z hz hc hx
  rw [threadSites_append] at hx
  rcases List.mem_cons.1 hz with rfl | hz
  · rw [Function.update_self] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.rest.new c v hx (h.new_mem h.v_mem)
    · have h1 : used c w = [] := used_eq_nil (h.ne_class hc)
      rcases h.mem_sites hx with ⟨z, hz, -⟩ | h2 | h2
      · obtain ⟨h3, h4, h5⟩ := h.mem_waitAt hz
        exact h.new_class z h3 h4 c h5 hc
      · rw [h.D_eq_nil hc] at h2
        exact List.not_mem_nil h2
      · rw [h1] at h2
        exact List.not_mem_nil h2
  · obtain ⟨h1, h2, h3⟩ := mem_oldSites.1 hz
    have h4 : c = (pr' z).1 ∨ c = (pr' z).2 := by rwa [h.old_class z h1 h2 h3]
    rw [h.update_old hz] at hx
    have h0 := h.rest.partner z h1
    rcases List.mem_append.1 hx with hx | hx
    · exact h.rest.fresh c z h1 h4 hx
    · rcases h.mem_sites hx with ⟨z', hz', h5⟩ | h5 | h5
      · obtain ⟨h6, h7, h8⟩ := h.mem_waitAt hz'
        refine h.partner_ne h1 h4 h6 h8 ?_ h5
        rintro rfl
        exact h7 ⟨h2, h3⟩
      · exact h0 (h.waits _ (h.mem_D h5).1).1
      · exact h0 (h.new_mem (h.mem_entries_used h5).1)

theorem one_le_length : 1 ≤ A.length := List.length_pos_of_mem h.v_mem

theorem size (c : Fin 5) : (threadSites (T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w)))).length +
    2 * (u :: oldSites O p Z').length ≤ 5 * newBlocks P O := by
  have h1 := (h.sites_perm c).length_eq
  have h2 : (D c).length ≤ (newSites O p Z').length := (List.subperm_of_subset (h.side.nodup c) fun z hz =>
    mem_newSites.2 ⟨(h.mem_D hz).1, (h.mem_D hz).2.1, (h.mem_D hz).2.2.1⟩).length_le
  have h3 : (exits (used c w)).length ≤ (exitSites p Z').length :=
    (List.subperm_of_subset (exits_nodup (h.tour_nodup c)) fun z hz =>
      mem_exitSites.2 ⟨(h.exit c z (mem_exits.1 hz)).1, (h.exit c z (mem_exits.1 hz)).2.1⟩).length_le
  have h4 : (entries (used c w)).length ≤ A.length :=
    (List.subperm_of_subset (entries_nodup (h.tour_nodup c)) fun a ha => (h.mem_entries_used ha).1).length_le
  have h5 := length_sites O p Z'
  have h6 := h.rest.size c
  have h7 := h.count
  have h8 := h.one_le_length
  rw [threadSites_append, List.length_append, h1]
  simp only [waitAt, List.length_append, List.length_map, List.length_cons]
  omega

theorem A_unique {a a' : Fin n} (ha : a ∈ A) (ha' : a' ∈ A) (haa : SameBlock P a a') : a = a' := by
  by_contra hne
  exact rel_of_pairwise (R := fun x y => ¬ SameBlock P x y) (fun h' h'' => h' h''.symm) h.sep a ha a' ha' hne haa

/-- The ends of the links of a class in the new blocks of this stage. -/
theorem ends_separated (c : Fin 5) :
    (E c ++ (entries (used c w) ++ if c = (pr u).1 ∨ c = (pr u).2 then [v] else [])).Pairwise
      fun x y => ¬ SameBlock P x y := by
  have hv : ∀ y ∈ (if c = (pr u).1 ∨ c = (pr u).2 then [v] else [] : List (Fin n)), c = (pr u).1 ∨ c = (pr u).2 := by
    intro y hy
    split_ifs at hy with h1
    · exact h1
    · exact (List.not_mem_nil hy).elim
  refine List.pairwise_append.2 ⟨h.side.separated c, List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨Y, h1, h2⟩ := List.subperm_of_subset (entries_nodup (h.tour_nodup c)) fun a ha => (h.mem_entries_used ha).1
    exact (h1.pairwise_iff fun {x y} (hxy : ¬ SameBlock P x y) h' => hxy h'.symm).1 (h.sep.sublist h2)
  · split_ifs
    · exact List.pairwise_singleton _ _
    · exact .nil
  · intro x hx y hy
    rw [used_eq_nil (h.ne_class (hv y hy))] at hx
    exact (List.not_mem_nil hx).elim
  · intro x hx y hy hxy
    obtain ⟨a, ha, hax, hc⟩ := h.side.ends_mem c x hx
    rcases List.mem_append.1 hy with h1 | h1
    · obtain ⟨h2, h3⟩ := h.mem_entries_used h1
      exact h3 (h.A_unique ha h2 (hax.trans h.valid hxy) ▸ hc)
    · exact h.end_class a ha (hc ▸ hv y h1)

theorem ends_mem {c : Fin 5} {x : Fin n}
    (hx : x ∈ E c ++ (entries (used c w) ++ if c = (pr u).1 ∨ c = (pr u).2 then [v] else [])) : x ∈ O' := by
  rcases List.mem_append.1 hx with h1 | h1
  · obtain ⟨a, ha, hax, -⟩ := h.side.ends_mem c x h1
    exact h.closed a x hax (h.new_mem ha)
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact h.new_mem (h.mem_entries_used h1).1
    · split_ifs at h1
      · exact List.mem_singleton.1 h1 ▸ h.new_mem h.v_mem
      · exact (List.not_mem_nil h1).elim

theorem map_partners (c : Fin 5) :
    ((u :: oldSites O p Z').filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map (Function.update b' u v) =
      (if c = (pr u).1 ∨ c = (pr u).2 then [v] else []) ++
        ((oldSites O p Z').filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map b' := by
  have h1 : ((oldSites O p Z').filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map (Function.update b' u v) =
      ((oldSites O p Z').filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map b' :=
    List.map_congr_left fun z hz => h.update_old (List.mem_of_mem_filter hz)
  by_cases hc : c = (pr u).1 ∨ c = (pr u).2
  · rw [List.filter_cons_of_pos (p := fun z => decide (c = (pr z).1 ∨ c = (pr z).2)) (by simpa using hc),
      List.map_cons, h1, Function.update_self]
    split_ifs
    rfl
  · rw [List.filter_cons_of_neg (p := fun z => decide (c = (pr z).1 ∨ c = (pr z).2)) (by simpa using hc), h1]
    split_ifs
    rfl

theorem separated {TL : Fin 5 → List (Edge n)} (hTL : ∀ c, linkEnds (TL c) = (used c w).map (tourSite b'))
    (c : Fin 5) : (linkEnds (Λ' c ++ (L c ++ TL c)) ++ ((u :: oldSites O p Z').filter fun z =>
      decide (c = (pr z).1 ∨ c = (pr z).2)).map (Function.update b' u v)).Pairwise fun x y => ¬ SameBlock P x y := by
  have h1 : (waitAt w D c ++ (oldSites O p Z').filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).Nodup := by
    refine List.nodup_append.2 ⟨h.waitAt_nodup c, (oldSites_nodup h.nodup).filter _, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨-, h2, h3⟩ := mem_oldSites.1 (List.mem_of_mem_filter hy)
    exact (h.mem_waitAt hx).2.1 ⟨h2, h3⟩
  have h2 := h.partners c h1 fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact ⟨(h.mem_waitAt hz).1, (h.mem_waitAt hz).2.2⟩
    · obtain ⟨h3, h4⟩ := List.mem_filter.1 hz
      obtain ⟨h5, h6, h7⟩ := mem_oldSites.1 h3
      exact ⟨h5, by rw [h.old_class z h5 h6 h7]; exact of_decide_eq_true h4⟩
  have h3 : ∀ x ∈ linkEnds (Λ' c) ++ (waitAt w D c ++ (oldSites O p Z').filter fun z =>
      decide (c = (pr z).1 ∨ c = (pr z).2)).map b', x ∉ O' := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.rest.new c x (mem_threadSites_of_mem_linkEnds (h.rest.start c).1 hx)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      refine h.rest.partner z ?_
      rcases List.mem_append.1 hz with hz | hz
      · exact (h.mem_waitAt hz).1
      · exact (mem_oldSites.1 (List.mem_of_mem_filter hz)).1
  have h4 := List.pairwise_append.2 ⟨h2, h.ends_separated c, fun x hx y hy hxy => h.same_ne (h.ends_mem hy) (h3 x hx)
    hxy.symm⟩
  refine (List.Perm.pairwise_iff (fun {x y} (hxy : ¬ SameBlock P x y) h' => hxy h'.symm) ?_).1 h4
  rw [h.map_partners c, linkEnds_append, linkEnds_append, hTL c]
  refine List.Perm.trans ?_ ((((List.Perm.refl _).append ((h.side.ends c).symm.append
    (tourSite_perm b' (used c w)).symm))).append_right _)
  refine List.perm_iff_count.2 fun x => ?_
  simp only [waitAt, List.map_append, List.count_append]
  omega

theorem connected {TL : Fin 5 → List (Edge n)}
    (hTL : w.IsChain fun i j => ∃ l ∈ TL j.1, IsGate l (tourSite b' i.2) (tourSite b' j.2)) :
    ∀ x, x ∉ O → ∃ z ∈ u :: oldSites O p Z',
      Relation.ReflTransGen (Linked P fun c => Λ' c ++ (L c ++ TL c)) x (Function.update b' u v z) := by
  -- all sites of the tour are connected with `v`
  have hw : ∀ i ∈ w, Relation.ReflTransGen (Linked P fun c => Λ' c ++ (L c ++ TL c)) (tourSite b' i.2) v := by
    obtain ⟨iv, hiv, hv⟩ := h.all_entries v h.v_mem
    have hv' : tourSite b' iv.2 = v := by rw [hv]; rfl
    intro i hi
    have key : ∀ i₀ w₀, w = i₀ :: w₀ →
        Relation.ReflTransGen (Linked P fun c => Λ' c ++ (L c ++ TL c)) (tourSite b' i.2) v := by
      rintro i₀ w₀ rfl
      have h1 := tour_connected (P := P) (b := b') (Λ := fun c => Λ' c ++ (L c ++ TL c)) i₀ w₀ (hTL.imp (by
        rintro x y ⟨l, hl, hxy⟩
        exact ⟨l, List.mem_append_right _ (List.mem_append_right _ hl), hxy⟩))
      exact (h1 i hi).trans (linked_path_symm (hv' ▸ h1 iv hiv))
    rcases hcw : w with _ | ⟨i₀, w₀⟩
    · rw [hcw] at hi
      exact (List.not_mem_nil hi).elim
    · exact key i₀ w₀ hcw
  have hA : ∀ a ∈ A, Relation.ReflTransGen (Linked P fun c => Λ' c ++ (L c ++ TL c)) a v := fun a ha => by
    obtain ⟨i, hi, hia⟩ := h.all_entries a ha
    have h1 := hw i hi
    rwa [hia] at h1
  intro x hx
  by_cases hx' : x ∈ O'
  · obtain ⟨a, ha, hxa⟩ := h.cover x hx' hx
    refine ⟨u, List.mem_cons_self, ?_⟩
    rw [Function.update_self]
    exact .head (Or.inl hxa) (hA a ha)
  · obtain ⟨z, hz, hxz⟩ := h.rest.connected x hx'
    have h1 : Relation.ReflTransGen (Linked P fun c => Λ' c ++ (L c ++ TL c)) x (b' z) :=
      linked_path_mono (fun c l hl => List.mem_append_left _ hl) hxz
    by_cases hzp : Touched p z
    · obtain ⟨i, hi, hiz⟩ := h.all_exits z hz hzp
      have h2 := hw i hi
      rw [hiz] at h2
      refine ⟨u, List.mem_cons_self, ?_⟩
      rw [Function.update_self]
      exact h1.trans h2
    by_cases hzO : z ∈ O
    · have h2 : z ∈ oldSites O p Z' := mem_oldSites.2 ⟨hz, hzO, hzp⟩
      refine ⟨z, List.mem_cons_of_mem _ h2, ?_⟩
      rwa [h.update_old h2]
    · obtain ⟨a, ha, hza⟩ := h.cover z (h.waits z hz).1 hzO
      have h2 := h.side.connected a ha z (mem_sideSites.2 ⟨⟨hz, hzO, hzp⟩, hza.symm⟩)
      refine ⟨u, List.mem_cons_self, ?_⟩
      rw [Function.update_self]
      exact (h1.trans (linked_path_mono (fun c l hl => List.mem_append_right _ (List.mem_append_left _ hl)) h2)).trans
        (hA a ha)

/-! ## The runs -/

theorem untouched {x : Fin n} (hx : x ∉ O') : x ≠ u ∧ ¬ Touched p x :=
  ⟨fun h1 => hx (h1 ▸ h.sub h.u_old), fun h1 => hx (h.touched x h1)⟩

/-- Threads that wait at old sites are not touched. -/
theorem untouched_waiting {c : Fin 5} {D₁ : List (Fin n)} {Q₁ : List (Thread n)} (hw : Waiting pr' b' c D₁ Q₁)
    (hD : ∀ z ∈ D₁, z ∈ Z' ∧ ¬ Touched p z) : ∀ x ∈ threadSites Q₁, x ≠ u ∧ ¬ Touched p x := by
  intro x hx
  rcases hw.mem_sites hx with h1 | ⟨z, hz, rfl⟩
  · exact ⟨(h.waits x (hD x h1).1).2, (hD x h1).2⟩
  · exact h.untouched (h.rest.partner z (hD z hz).1)

theorem old_waiting {c : Fin 5} {D₁ : List (Fin n)} {Q₁ : List (Thread n)}
    (hw : Waiting pr (Function.update b' u v) c D₁ Q₁) (hD : ∀ z ∈ D₁, z ∈ oldSites O p Z') :
    Waiting pr' b' c D₁ Q₁ :=
  hw.congr (fun z hz => by
    obtain ⟨h1, h2, h3⟩ := mem_oldSites.1 (hD z hz)
    exact h.old_class z h1 h2 h3) fun z hz => (h.update_old (hD z hz)).symm

/-- The run for a class that `u` does not have. -/
theorem run_of_not {c : Fin 5} (hc : ¬ (c = (pr u).1 ∨ c = (pr u).2))
    (hr : ∀ F : List (Thread n), (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) → ∀ f, ∃ k f',
      k ≤ 4 * (A.length + (exitSites p Z').length) ∧ Run ⟨atLevel 0 (tourIn (bareStation b') c w) ++ F, none, f⟩ p k
        ⟨atLevel 1 (tourOut (bareStation b') c w) ++ F, none, f'⟩)
    {D₁ : List (Fin n)} {Q₁ : List (Thread n)} (hn : D₁.Nodup) (hD : ∀ z ∈ D₁, z ∈ u :: oldSites O p Z')
    (hw : Waiting pr (Function.update b' u v) c D₁ Q₁) (f : Option (Edge n)) :
    ∃ k f', k + 4 * (u :: oldSites O p Z').length ≤ 16 * newBlocks P O ∧
      Run ⟨T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w)) ++ Q₁, none, f⟩ (W'' ++ p) k ⟨[], none, f'⟩ := by
  have hD' : ∀ z ∈ D₁, z ∈ oldSites O p Z' := fun z hz => by
    rcases List.mem_cons.1 (hD z hz) with rfl | h1
    · exact (hc (hw.mem_class _ hz)).elim
    · exact h1
  have hw' := h.old_waiting hw hD'
  have hF : ∀ x ∈ threadSites (T' c ++ (Q c ++ Q₁)), x ≠ u ∧ ¬ Touched p x := by
    intro x hx
    rw [threadSites_append, threadSites_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.untouched (h.rest.new c x hx)
    rcases List.mem_append.1 hx with hx | hx
    · exact h.untouched_waiting (h.side.waiting c) (fun z hz => ⟨(h.mem_D hz).1, (h.mem_D hz).2.2.1⟩) x hx
    · exact h.untouched_waiting hw' (fun z hz => ⟨(mem_oldSites.1 (hD' z hz)).1, (mem_oldSites.1 (hD' z hz)).2.2⟩) x hx
  obtain ⟨k, f₁, hk, r₁⟩ := hr _ hF f
  obtain ⟨Q₂, hQ₂, r₂⟩ := tour_after (pr := pr') (b := b') (c := c) none f₁ w (T' c ++ (Q c ++ Q₁))
    fun z hz => (h.exit c z (mem_exits.1 hz)).2.2
  have hn' : (waitAt w D c ++ D₁).Nodup := List.nodup_append.2 ⟨h.waitAt_nodup c, hn, fun x hx y hy hxy => by
    subst hxy
    exact (h.mem_waitAt hx).2.1 (mem_oldSites.1 (hD' x hy)).2⟩
  obtain ⟨k', f₂, hk', r₃⟩ := h.rest.run c (waitAt w D c ++ D₁) (Q c ++ Q₂ ++ Q₁) hn' (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact (h.mem_waitAt hz).1
    · exact (mem_oldSites.1 (hD' z hz)).1) (((h.side.waiting c).append hQ₂).append hw') f₁
  refine ⟨k' + k, f₂, ?_, Run.trans (Run.free_trans (.of_perm ?_ _ _) (r₁.trans_free (r₂.trans_free (.of_perm ?_ _ _))))
    r₃⟩
  · have h5 := length_sites O p Z'
    have h7 := h.count
    have h8 := h.one_le_length
    simp only [List.length_cons]
    omega
  · classical
    refine List.perm_iff_count.2 fun x => ?_
    simp only [List.count_append]
    omega
  · classical
    refine List.perm_iff_count.2 fun x => ?_
    simp only [List.count_append]
    omega

/-- The run for a class of `u`. -/
theorem run_of_class {c : Fin 5} (hc : c = (pr u).1 ∨ c = (pr u).2)
    (hr : ∀ (i : ℕ) (t : List (Fin n)) (F : List (Thread n)), i < 3 → Even t.length →
      (∀ x ∈ t, x ≠ u ∧ ¬ Touched p x) → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) → ∀ f, ∃ k f' t', k ≤ 8 ∧
        (t' = t ∨ t' = t.reverse) ∧ Run ⟨⟨i, t.reverse ++ [u, v]⟩ :: F, none, f⟩ p k ⟨⟨i + 1, t'⟩ :: F, none, f'⟩)
    {D₁ : List (Fin n)} {Q₁ : List (Thread n)} (hn : D₁.Nodup) (hD : ∀ z ∈ D₁, z ∈ u :: oldSites O p Z')
    (hw : Waiting pr (Function.update b' u v) c D₁ Q₁) (f : Option (Edge n)) :
    ∃ k f', k + 4 * (u :: oldSites O p Z').length ≤ 16 * newBlocks P O ∧
      Run ⟨T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w)) ++ Q₁, none, f⟩ (W'' ++ p) k ⟨[], none, f'⟩ := by
  have hQ : Q c = [] := by
    have h1 := h.side.waiting c
    rw [h.D_eq_nil hc] at h1
    exact h1.eq_nil
  have hT : T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w)) = T' c := by
    rw [hQ, tourIn_eq_nil _ (h.ne_class hc)]
    exact List.append_nil _
  have h5 := length_sites O p Z'
  have h7 := h.count
  have h8 := h.one_le_length
  have hT' : ∀ x ∈ threadSites (T' c), x ≠ u ∧ ¬ Touched p x := fun x hx => h.untouched (h.rest.new c x hx)
  rw [hT]
  by_cases hu : u ∈ D₁
  · obtain ⟨i, t, D₀, D₂, Q₂, hi, hQ₂, hD₂, hw₂, ht⟩ := hw.extract hu
    rw [Function.update_self] at hQ₂
    have hn₂ := hD₂.nodup_iff.1 hn
    obtain ⟨hn₃, hn₄⟩ := List.nodup_cons.1 hn₂
    have hold : ∀ z ∈ D₀ ++ D₂, z ∈ oldSites O p Z' := fun z hz => by
      rcases List.mem_cons.1 (hD z (hD₂.mem_iff.2 (List.mem_cons_of_mem _ hz))) with rfl | h1
      · exact (hn₃ hz).elim
      · exact h1
    have hcls : ∀ z ∈ D₀ ++ D₂, c = (pr' z).1 ∨ c = (pr' z).2 := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := mem_oldSites.1 (hold z hz)
      rw [h.old_class z h1 h2 h3]
      exact hw.mem_class z (hD₂.mem_iff.2 (List.mem_cons_of_mem _ hz))
    have hw₂' := h.old_waiting hw₂ fun z hz => hold z (List.mem_append_right _ hz)
    have hF : ∀ x ∈ threadSites (T' c ++ Q₂), x ≠ u ∧ ¬ Touched p x := by
      intro x hx
      rw [threadSites_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hT' x hx
      · exact h.untouched_waiting hw₂' (fun z hz => by
          obtain ⟨h1, -, h3⟩ := mem_oldSites.1 (hold z (List.mem_append_right _ hz))
          exact ⟨h1, h3⟩) x hx
    have ht' : Even t.length ∧ ∀ x ∈ t, x ≠ u ∧ ¬ Touched p x := by
      rcases ht with ⟨rfl, -⟩ | ⟨z, rfl, rfl, -⟩
      · exact ⟨Even.zero, fun x hx => (List.not_mem_nil hx).elim⟩
      · have hz := hold z (List.mem_append_left _ (List.mem_singleton_self z))
        obtain ⟨h1, -, h3⟩ := mem_oldSites.1 hz
        refine ⟨even_two, fun x hx => ?_⟩
        rw [h.update_old hz] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨(h.waits x h1).2, h3⟩
        · exact List.mem_singleton.1 hx ▸ h.untouched (h.rest.partner z h1)
    -- the thread of `u` in front
    have r₀ : Run ⟨T' c ++ Q₁, none, f⟩ [] 0 ⟨⟨i, t.reverse ++ [u, v]⟩ :: (T' c ++ Q₂), none, f⟩ := by
      rcases hQ₂ with h1 | h1
      · exact .of_perm ((h1.append_left _).trans List.perm_middle) _ _
      · exact (Run.of_perm ((h1.append_left _).trans List.perm_middle) _ _).trans_free
          (.flip_head (by simp) _ _)
    obtain ⟨k, f₁, t', hk, htt, r₁⟩ := hr i t (T' c ++ Q₂) hi ht'.1 ht'.2 hF f
    -- afterwards it waits at `D₀`, or it is finished
    have hafter : ∃ Q₀, Waiting pr' b' c D₀ Q₀ ∧
        Run ⟨⟨i + 1, t'⟩ :: (T' c ++ Q₂), none, f₁⟩ [] 0 ⟨Q₀ ++ (T' c ++ Q₂), none, f₁⟩ := by
      rcases ht with ⟨rfl, rfl⟩ | ⟨z, rfl, rfl, hi'⟩
      · obtain rfl : t' = [] := by simpa using htt
        exact ⟨[], .nil, .drop_head _ _⟩
      · have hz : z ∈ [z] ++ D₂ := List.mem_append_left _ (List.mem_singleton_self z)
        refine ⟨[⟨i + 1, [z, b' z]⟩], .one (by omega) (hcls z hz) .nil, ?_⟩
        rw [h.update_old (hold z hz)] at htt
        rcases htt with rfl | rfl
        · exact .refl _
        · exact .flip_head (by simp) _ _
    obtain ⟨Q₀, hQ₀, r₂⟩ := hafter
    obtain ⟨k', f₂, hk', r₃⟩ := h.rest.run c (D₀ ++ D₂) (Q₀ ++ Q₂) hn₄ (fun z hz => (mem_oldSites.1 (hold z hz)).1)
      (hQ₀.append hw₂') f₁
    refine ⟨k' + k, f₂, ?_, Run.trans (r₀.free_trans (r₁.trans_free (r₂.trans_free (.of_perm ?_ _ _)))) r₃⟩
    · simp only [List.length_cons]
      omega
    · classical
      refine List.perm_iff_count.2 fun x => ?_
      simp only [List.count_append]
      omega
  · have hold : ∀ z ∈ D₁, z ∈ oldSites O p Z' := fun z hz => by
      rcases List.mem_cons.1 (hD z hz) with rfl | h1
      · exact (hu hz).elim
      · exact h1
    have hw' := h.old_waiting hw hold
    obtain ⟨f₁, r₁⟩ := Run.pass_all (T := T' c ++ Q₁) (W := p) (fun x hx => by
      rw [threadSites_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (hT' x hx).2
      · exact (h.untouched_waiting hw' (fun z hz => by
          obtain ⟨h1, -, h3⟩ := mem_oldSites.1 (hold z hz)
          exact ⟨h1, h3⟩) x hx).2) none f
    obtain ⟨k', f₂, hk', r₂⟩ := h.rest.run c D₁ Q₁ hn (fun z hz => (mem_oldSites.1 (hold z hz)).1) hw' f₁
    refine ⟨k', f₂, ?_, by simpa using r₁.trans r₂⟩
    simp only [List.length_cons]
    omega

/-- **The links and readings for `O`.** The two hypotheses are what `exists_stage` gives for the tour, and for the two
sites `u` and `v`. -/
theorem frontier
    (hr : ∀ c, ¬ (c = (pr u).1 ∨ c = (pr u).2) → ∀ F : List (Thread n), (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) →
      ∀ f, ∃ k f', k ≤ 4 * (A.length + (exitSites p Z').length) ∧
        Run ⟨atLevel 0 (tourIn (bareStation b') c w) ++ F, none, f⟩ p k
          ⟨atLevel 1 (tourOut (bareStation b') c w) ++ F, none, f'⟩)
    (hr' : ∀ (i : ℕ) (t : List (Fin n)) (F : List (Thread n)), i < 3 → Even t.length →
      (∀ x ∈ t, x ≠ u ∧ ¬ Touched p x) → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) → ∀ f, ∃ k f' t', k ≤ 8 ∧
        (t' = t ∨ t' = t.reverse) ∧ Run ⟨⟨i, t.reverse ++ [u, v]⟩ :: F, none, f⟩ p k ⟨⟨i + 1, t'⟩ :: F, none, f'⟩) :
    ∃ Λ T, Frontier P O (W'' ++ p) (u :: oldSites O p Z') pr (Function.update b' u v) Λ T := by
  obtain ⟨TL, h1, h2, h3⟩ := exists_tour_links (P := P) w h.tourSites_nodup
  refine ⟨fun c => Λ' c ++ (L c ++ TL c), fun c => T' c ++ (Q c ++ atLevel 0 (tourIn (bareStation b') c w)),
    h.partner_new, h.start h2, h.new_sites, h.fresh, h.size, h.separated h1, h.connected h3, ?_⟩
  intro c D₁ Q₁ hn hD hw f
  by_cases hc : c = (pr u).1 ∨ c = (pr u).2
  · exact h.run_of_class hc hr' hn hD hw f
  · exact h.run_of_not hc (hr c hc) hn hD hw f

end Facts

end Stage

end StrongKDesign

end
