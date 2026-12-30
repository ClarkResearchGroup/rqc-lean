import Designs.Weak.Relative.HigherMoments.EveryCircuit.Waiting

/-!
# Links at several sites of one block

At several sites `z₁, z₂, ...` of one block threads wait for the rest of a window. The rest will join them with their
partners `b z₁, b z₂, ...`, which are in other blocks. The links between the block and `b z₁`, between `b z₁` and
`b z₂`, and so on connect all these blocks with each other. Two classes are used in turn, so in each class every site
`zᵢ` is on one thread at most, and the block itself is the end of one link at most.

## Main definitions and results

* `SideLinks`: links `L`, sites `D` and threads `Q` of each class.
* **`exists_sideLinks`**: the links for one block.
* **`exists_sideLinks_all`**: the links for several blocks together.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- **The links at the sites `Z` of one block**: `L` are the links of each class, `D` the sites at which their threads
wait, `Q` the threads. -/
structure SideLinks (P : List (Finset (Fin n))) (pr : Fin n → Fin 5 × Fin 5) (b : Fin n → Fin n) (Z : List (Fin n))
    (L : Fin 5 → List (Edge n)) (D : Fin 5 → List (Fin n)) (Q : Fin 5 → List (Thread n)) : Prop where
  waiting : ∀ c, Waiting pr b c (D c) (Q c)
  sublist : ∀ c, (D c).Sublist Z
  start : ∀ c, List.Forall₂ (StartsAs P) (L c) (Q c)

variable {P : List (Finset (Fin n))} {pr : Fin n → Fin 5 × Fin 5} {b : Fin n → Fin n}

/-- The links between neighbours in the list `z :: Z`, in two classes in turn. The first of them has the class `a`. -/
theorem exists_sideLinks_chain {O : Finset (Fin n)} (hO : O ∈ P) (Z : List (Fin n)) :
    ∀ (z : Fin n) (a a' : Fin 5), a ≠ a' → (∀ x ∈ z :: Z, a = (pr x).1 ∨ a = (pr x).2) →
      (∀ x ∈ z :: Z, a' = (pr x).1 ∨ a' = (pr x).2) → (z :: Z).Nodup → (∀ x ∈ z :: Z, x ∈ O) →
        (z :: Z).Pairwise (fun x y => b x ≠ b y) →
          ∃ L D Q, SideLinks P pr b (z :: Z) L D Q ∧ z ∉ D a' ∧ (∀ c, linkEnds (L c) = (D c).map b) ∧
            ∀ x ∈ z :: Z, Relation.ReflTransGen (Linked P L) (b x) (b z) := by
  induction Z with
  | nil =>
    intro z a a' _ _ _ _ _ _
    refine ⟨fun _ => [], fun _ => [], fun _ => [], ⟨fun _ => .nil, fun _ => List.nil_sublist _, fun _ => .nil⟩,
      List.not_mem_nil, fun _ => rfl, ?_⟩
    intro x hx
    obtain rfl := List.mem_singleton.1 hx
    exact .refl
  | cons z' Z ih =>
    intro z a a' haa ha ha' hZ hZO hb
    obtain ⟨L, D, Q, h, hz', hends, hcon⟩ := ih z' a' a haa.symm (fun x hx => ha' x (List.mem_cons_of_mem _ hx))
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.1 hZ).2
      (fun x hx => hZO x (List.mem_cons_of_mem _ hx)) (List.pairwise_cons.1 hb).2
    have hne : b z ≠ b z' := (List.pairwise_cons.1 hb).1 z' List.mem_cons_self
    have hsub : ∀ c, (D c).Sublist (z :: z' :: Z) := fun c => (h.sublist c).cons z
    have hsub' : (D a).Sublist Z := by
      rcases List.sublist_cons_iff.1 (h.sublist a) with h1 | ⟨r, hr, -⟩
      · exact h1
      · exact (hz' (hr ▸ List.mem_cons_self)).elim
    refine ⟨Function.update L a (⟨(b z, b z'), hne⟩ :: L a), Function.update D a (z :: z' :: D a),
      Function.update Q a (⟨0, [b z, z, z', b z']⟩ :: Q a), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        exact .two (by norm_num) (ha z (by simp)) (ha z' (by simp)) (h.waiting c)
      · simpa only [Function.update_of_ne hc] using h.waiting c
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        exact (hsub'.cons_cons z').cons_cons z
      · simpa only [Function.update_of_ne hc] using hsub c
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        exact .cons ⟨rfl, [z, z'], .cons ⟨O, hO, hZO z (by simp), hZO z' (by simp)⟩ .nil, rfl⟩ (h.start c)
      · simpa only [Function.update_of_ne hc] using h.start c
    · rw [Function.update_of_ne haa.symm]
      exact fun hz => (List.nodup_cons.1 hZ).1 ((h.sublist a').subset hz)
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        change [b z, b z'] ++ linkEnds (L c) = b z :: b z' :: (D c).map b
        rw [hends c]
        rfl
      · simpa only [Function.update_of_ne hc] using hends c
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .refl
      · refine (linked_path_mono (fun c l hl => ?_) (hcon x hx)).tail
          (Or.inr ⟨a, ⟨(b z, b z'), hne⟩, by simp, Or.inr ⟨rfl, rfl⟩⟩)
        rcases eq_or_ne c a with rfl | hc
        · simpa only [Function.update_self] using List.mem_cons_of_mem _ hl
        · simpa only [Function.update_of_ne hc] using hl

/-- **The links between a block `O`, the first site of the list `Z`, the second one, and so on.** The first link has the
class `a`, and it is the only one that has an end in `O`. -/
theorem exists_sideLinks {O : Finset (Fin n)} (hO : O ∈ P) (Z : List (Fin n)) {a a' : Fin 5} (haa : a ≠ a')
    (ha : ∀ x ∈ Z, a = (pr x).1 ∨ a = (pr x).2) (ha' : ∀ x ∈ Z, a' = (pr x).1 ∨ a' = (pr x).2) (hZ : Z.Nodup)
    (hZO : ∀ x ∈ Z, x ∈ O) (hbO : ∀ x ∈ Z, b x ∉ O) (hb : Z.Pairwise fun x y => b x ≠ b y) :
    ∃ L D Q, SideLinks P pr b Z L D Q ∧
      (∀ c, linkEnds (L c) = (D c).map b ∨ c = a ∧ ∃ z ∈ Z, linkEnds (L c) = z :: (D c).map b) ∧
        ∀ x ∈ Z, ∃ o ∈ O, Relation.ReflTransGen (Linked P L) (b x) o := by
  rcases Z with _ | ⟨z, Z⟩
  · refine ⟨fun _ => [], fun _ => [], fun _ => [], ⟨fun _ => .nil, fun _ => List.nil_sublist _, fun _ => .nil⟩,
      fun _ => Or.inl rfl, ?_⟩
    intro x hx
    exact (List.not_mem_nil hx).elim
  obtain ⟨L, D, Q, h, hz, hends, hcon⟩ := exists_sideLinks_chain (b := b) hO Z z a' a haa.symm ha' ha hZ hZO hb
  have hzO : z ∈ O := hZO z List.mem_cons_self
  have hne : z ≠ b z := fun h' => hbO z List.mem_cons_self (h' ▸ hzO)
  have hsub' : (D a).Sublist Z := by
    rcases List.sublist_cons_iff.1 (h.sublist a) with h1 | ⟨r, hr, -⟩
    · exact h1
    · exact (hz (hr ▸ List.mem_cons_self)).elim
  refine ⟨Function.update L a (⟨(z, b z), hne⟩ :: L a), Function.update D a (z :: D a),
    Function.update Q a (⟨0, [z, b z]⟩ :: Q a), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c
    rcases eq_or_ne c a with rfl | hc
    · simp only [Function.update_self]
      exact .one (by norm_num) (ha z List.mem_cons_self) (h.waiting c)
    · simpa only [Function.update_of_ne hc] using h.waiting c
  · intro c
    rcases eq_or_ne c a with rfl | hc
    · simp only [Function.update_self]
      exact hsub'.cons_cons z
    · simpa only [Function.update_of_ne hc] using h.sublist c
  · intro c
    rcases eq_or_ne c a with rfl | hc
    · simp only [Function.update_self]
      exact .cons ⟨rfl, [], .nil, rfl⟩ (h.start c)
    · simpa only [Function.update_of_ne hc] using h.start c
  · intro c
    rcases eq_or_ne c a with rfl | hc
    · refine Or.inr ⟨rfl, z, List.mem_cons_self, ?_⟩
      simp only [Function.update_self]
      change [z, b z] ++ linkEnds (L c) = z :: b z :: (D c).map b
      rw [hends c]
      rfl
    · refine Or.inl ?_
      simpa only [Function.update_of_ne hc] using hends c
  · intro x hx
    refine ⟨z, hzO, (linked_path_mono (fun c l hl => ?_) (hcon x hx)).tail
      (Or.inr ⟨a, ⟨(z, b z), hne⟩, by simp, Or.inr ⟨rfl, rfl⟩⟩)⟩
    rcases eq_or_ne c a with rfl | hc
    · simpa only [Function.update_self] using List.mem_cons_of_mem _ hl
    · simpa only [Function.update_of_ne hc] using hl

/-- What `exists_sideLinks_all` provides for the blocks of the sites `A` and the sites `Sd a` of the block of `a`. The
list `E` contains the ends of links in these blocks; in the block of `a` there is one at most, in the class `cl a`. -/
structure SideLinksAll (P : List (Finset (Fin n))) (pr : Fin n → Fin 5 × Fin 5) (b : Fin n → Fin n) (A : List (Fin n))
    (Sd : Fin n → List (Fin n)) (cl : Fin n → Fin 5) (L : Fin 5 → List (Edge n)) (D E : Fin 5 → List (Fin n))
    (Q : Fin 5 → List (Thread n)) : Prop where
  waiting : ∀ c, Waiting pr b c (D c) (Q c)
  nodup : ∀ c, (D c).Nodup
  mem : ∀ c, ∀ z ∈ D c, ∃ a ∈ A, z ∈ Sd a
  start : ∀ c, List.Forall₂ (StartsAs P) (L c) (Q c)
  ends : ∀ c, (linkEnds (L c)).Perm (E c ++ (D c).map b)
  separated : ∀ c, (E c).Pairwise fun x y => ¬ SameBlock P x y
  ends_mem : ∀ c, ∀ x ∈ E c, ∃ a ∈ A, SameBlock P a x ∧ c = cl a
  connected : ∀ a ∈ A, ∀ z ∈ Sd a, Relation.ReflTransGen (Linked P L) (b z) a

/-- **The links at sites of several blocks**, given by one site `a ∈ A` of each block. -/
theorem exists_sideLinks_all (hP : ValidP P) (Sd : Fin n → List (Fin n)) (cl cl' : Fin n → Fin 5) :
    ∀ A : List (Fin n), A.Pairwise (fun x y => ¬ SameBlock P x y) →
      (∀ a ∈ A, cl a ≠ cl' a ∧ (Sd a).Nodup ∧ ((Sd a).Pairwise fun x y => b x ≠ b y) ∧ ∀ z ∈ Sd a, SameBlock P a z ∧
        ¬ SameBlock P a (b z) ∧ (cl a = (pr z).1 ∨ cl a = (pr z).2) ∧ (cl' a = (pr z).1 ∨ cl' a = (pr z).2)) →
        ∃ L D E Q, SideLinksAll P pr b A Sd cl L D E Q
  | [], _, _ => ⟨fun _ => [], fun _ => [], fun _ => [], fun _ => [], fun _ => .nil, fun _ => List.nodup_nil,
      fun _ _ hz => (List.not_mem_nil hz).elim, fun _ => .nil, fun _ => .refl _, fun _ => .nil,
      fun _ _ hx => (List.not_mem_nil hx).elim, fun _ ha => (List.not_mem_nil ha).elim⟩
  | a :: A, hA, h => by
    obtain ⟨hA1, hA2⟩ := List.pairwise_cons.1 hA
    obtain ⟨L, D, E, Q, H⟩ := exists_sideLinks_all hP Sd cl cl' A hA2 fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2, h3, h4⟩ := h a List.mem_cons_self
    obtain ⟨B, hB, haB⟩ := hP.2 a
    have hBa : ∀ {x}, SameBlock P a x → x ∈ B := fun ⟨C, hC, haC, hxC⟩ => hP.eq_of_mem hC hB haC haB ▸ hxC
    obtain ⟨L', D', Q', H', hends, hcon⟩ := exists_sideLinks (b := b) hB (Sd a) h1 (fun x hx => (h4 x hx).2.2.1)
      (fun x hx => (h4 x hx).2.2.2) h2 (fun x hx => hBa (h4 x hx).1)
      (fun x hx hx' => (h4 x hx).2.1 ⟨B, hB, haB, hx'⟩) h3
    have hE' : ∀ c, ∃ E' : List (Fin n), (linkEnds (L' c)).Perm (E' ++ (D' c).map b) ∧
        (E'.Pairwise fun x y => ¬ SameBlock P x y) ∧ ∀ x ∈ E', SameBlock P a x ∧ c = cl a := fun c => by
      rcases hends c with h5 | ⟨h5, z, hz, h6⟩
      · exact ⟨[], h5 ▸ .refl _, .nil, fun _ hx => (List.not_mem_nil hx).elim⟩
      · refine ⟨[z], h6 ▸ .refl _, List.pairwise_singleton _ _, fun x hx => ?_⟩
        obtain rfl := List.mem_singleton.1 hx
        exact ⟨(h4 x hz).1, h5⟩
    choose E' hE1 hE2 hE3 using hE'
    -- sites of `Sd a` are not in the blocks of `A`
    have hne : ∀ x ∈ A, ∀ y z, SameBlock P x y → SameBlock P a z → ¬ SameBlock P y z := fun x hx y z hy hz hyz =>
      hA1 x hx ((hz.trans hP hyz.swap).trans hP hy.swap)
    refine ⟨fun c => L' c ++ L c, fun c => D' c ++ D c, fun c => E' c ++ E c, fun c => Q' c ++ Q c,
      fun c => (H'.waiting c).append (H.waiting c), fun c => ?_, fun c z hz => ?_, fun c => ?_, fun c => ?_,
      fun c => ?_, fun c x hx => ?_, fun x hx z hz => ?_⟩
    · refine List.nodup_append.2 ⟨(H'.sublist c).nodup h2, H.nodup c, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨a', ha', hxa'⟩ := H.mem c x hy
      exact hne a' ha' x x ((h a' (List.mem_cons_of_mem _ ha')).2.2.2 x hxa').1 (h4 x ((H'.sublist c).subset hx)).1
        (.refl hP x)
    · rcases List.mem_append.1 hz with hz | hz
      · exact ⟨a, List.mem_cons_self, (H'.sublist c).subset hz⟩
      · obtain ⟨a', ha', hz'⟩ := H.mem c z hz
        exact ⟨a', List.mem_cons_of_mem _ ha', hz'⟩
    · exact List.rel_append (H'.start c) (H.start c)
    · rw [linkEnds_append]
      refine ((hE1 c).append (H.ends c)).trans (List.perm_iff_count.2 fun x => ?_)
      simp only [List.map_append, List.count_append]
      omega
    · refine List.pairwise_append.2 ⟨hE2 c, H.separated c, fun x hx y hy hxy => ?_⟩
      obtain ⟨a', ha', hy', -⟩ := H.ends_mem c y hy
      exact hne a' ha' y x hy' (hE3 c x hx).1 hxy.swap
    · rcases List.mem_append.1 hx with hx | hx
      · exact ⟨a, List.mem_cons_self, hE3 c x hx⟩
      · obtain ⟨a', ha', hx'⟩ := H.ends_mem c x hx
        exact ⟨a', List.mem_cons_of_mem _ ha', hx'⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨o, ho, hzo⟩ := hcon z hz
        exact (linked_path_mono (fun c l hl => List.mem_append_left _ hl) hzo).tail (Or.inl ⟨B, hB, ho, haB⟩)
      · exact linked_path_mono (fun c l hl => List.mem_append_right _ hl) (H.connected x hx z hz)

end StrongKDesign

end
