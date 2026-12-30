import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingOrder

/-!
# The links of a window

For every window `W` and every partition `P` of the sites into blocks this file finds links that connect all blocks, in
at most five classes, and for each class a reading of the window that finishes all threads with a bounded number of
events for each block. No operator occurs.

## Main definitions and results

* `Waiting`: threads that wait at sites of the part already read for the rest of the window.
* **`exists_frontier`**: the statement for the rest of the window, after some blocks have been joined.
* `SideLinks`, `exists_sideLinks`: the links at the sites of one block, in two classes in turn.
* **`exists_links`**: the statement for a window. All constants are explicit: 5 classes, 24 events and sites for each
  block.

**Proof of `exists_frontier`**, by induction on the number of new blocks. Let `O` be the union of the old blocks. If
there is no new block, `Z = []`. Otherwise some gate `{u, v}` has `u ∈ O` and `v ∉ O`, since all sites are connected
to `O`. Take `p` and `r` from `exists_stage` for `W` and `u`. As `r` has no gate on `u`, this gate is in `p`, so `p`
touches the old site `u` and the block of `v`. Let `O'` be `O` and all blocks that `p` touches. The statement for `r`
and `O'` gives sites `Z'`. They are of three kinds: sites touched by `p` (*exits* of this stage), untouched sites of
new blocks touched by `p` (*side sites* of these blocks), and untouched sites in `O`. Let `Z` be `u` and the sites of
the third kind.

*Classes.* Given the two classes of `u`, the other three are used for the links of this stage. Apply `exists_stage` with
one touched site `a` of each new block as entries (with `a = v` for the block of `v`), and with the exits. A block
with side sites `z₁, ..., z_m` is replaced in the tour by the block and `z₁, ..., z_m`. All these links are inside the
block at the start: the threads are `[z₁, b₁]`, `[b₁, z₁, z₂, b₂]`, ..., and the link to the right neighbour has the
piece `r a = [b_m, z_m]`. Now both classes at each site of `Z'` are known, and the statement for `r` gives the ends
`b`. Set `b u = v`.

*Classes at the side sites.* Let `γ ≠ δ` be the classes of the links to the left and to the right neighbour of a block
with `m ≥ 1` side sites. The links between the block and `z₁`, between `z₁` and `z₂`, and so on need `m` classes
`c₁, ..., c_m` such that neighbours in `γ, c₁, ..., c_m, δ` are different; with three classes this is possible for every
`m ≥ 1`. The first or last station of the tour can be an exit. Then one of its two classes has no thread. For this
reason `Frontier.run` allows any part `D` of `Z`.

*Runs.* For a class of this stage: `exists_stage`, after which the threads are those of `Waiting` for `r`. For a class
`c` of `u`: if the thread of `u` is there, `exists_stage` with the two entries `u` and `v`, no exit, for the one class
in which the tour of two stations has its link; the sites `u` and `v = b u` disappear from the thread. If it is not
there, `Run.pass_all`.

*Count.* Let the stage have `m` new blocks, `j` exits and `i` side sites. Then `|Z| = |Z'| - j - i + 1`. For one class
the stage costs at most `4 (m + j)` or 8 events, so the number of events plus `4 |Z|` grows by at most `4 m + 8`, which
is at most `16 m`. For the sites of the threads: in one class each station has a link to one side at most, so an entry
has at most 3 sites, an exit 1 and a side site 2. So the number of sites plus `2 |Z|` grows by at most `3 m + 2`.

**Proof of `exists_links`.** Take `O` as one block. The sites `Z` that `exists_frontier` gives are side sites of this
block: the links are those between the block and `z₁`, between `z₁` and `z₂`, and so on, with two classes in turn. The
number of events is at most 16, and the number of sites at most 5, for each other block.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The threads of the class `c` that wait for the rest of the window at the sites `D` of the part already read. The two
classes at the site `z` are `pr z`, and `b z` is the site in the rest that will be joined with `z`. A thread waits at
one or at two sites. The level leaves room for the meetings that are still to come. -/
inductive Waiting (pr : Fin n → Fin 5 × Fin 5) (b : Fin n → Fin n) (c : Fin 5) : List (Fin n) → List (Thread n) → Prop
  | nil : Waiting pr b c [] []
  | one {D : List (Fin n)} {T : List (Thread n)} {z : Fin n} {i : ℕ} (hi : i ≤ 2) (hz : c = (pr z).1 ∨ c = (pr z).2)
      (h : Waiting pr b c D T) : Waiting pr b c (z :: D) (⟨i, [z, b z]⟩ :: T)
  | two {D : List (Fin n)} {T : List (Thread n)} {z z' : Fin n} {i : ℕ} (hi : i ≤ 1) (hz : c = (pr z).1 ∨ c = (pr z).2)
      (hz' : c = (pr z').1 ∨ c = (pr z').2) (h : Waiting pr b c D T) :
      Waiting pr b c (z :: z' :: D) (⟨i, [b z, z, z', b z']⟩ :: T)

/-- The number of blocks that are not contained in `O`. -/
def newBlocks (P : List (Finset (Fin n))) (O : Finset (Fin n)) : ℕ := P.countP fun B => decide (¬ B ⊆ O)

/-- One step in the graph of the gates and the blocks. -/
def Adjacent (P : List (Finset (Fin n))) (W : List (Edge n)) (x y : Fin n) : Prop :=
  SameBlock P x y ∨ ∃ e ∈ W, IsGate e x y

/-- One step in the graph of the links and the blocks. -/
def Linked (P : List (Finset (Fin n))) (Λ : Fin 5 → List (Edge n)) (x y : Fin n) : Prop :=
  SameBlock P x y ∨ ∃ c, ∃ l ∈ Λ c, IsGate l x y

/-- What the rest of the window provides, for given pairs `pr` of classes at the sites `Z`: the partners `b` of these
sites, links `Λ` between the new blocks, their threads `T`, and the runs. -/
structure Frontier (P : List (Finset (Fin n))) (O : Finset (Fin n)) (W' : List (Edge n)) (Z : List (Fin n))
    (pr : Fin n → Fin 5 × Fin 5) (b : Fin n → Fin n) (Λ : Fin 5 → List (Edge n)) (T : Fin 5 → List (Thread n)) :
    Prop where
  /-- the partners are in new blocks -/
  partner : ∀ z ∈ Z, b z ∉ O
  /-- the threads start at the links -/
  start : ∀ c, IsStart P (Λ c) (T c)
  /-- all their sites are in new blocks -/
  new : ∀ c, ∀ x ∈ threadSites (T c), x ∉ O
  /-- a partner of the class `c` is not on a thread of the class `c` -/
  fresh : ∀ c, ∀ z ∈ Z, c = (pr z).1 ∨ c = (pr z).2 → b z ∉ threadSites (T c)
  /-- the threads of a class have a bounded number of sites for each new block -/
  size : ∀ c, (threadSites (T c)).length + 2 * Z.length ≤ 5 * newBlocks P O
  /-- the ends of the links of one class and the partners of this class are in different blocks -/
  separated : ∀ c, (((Λ c).flatMap fun l => [l.1.1, l.1.2]) ++
    (Z.filter fun z => decide (c = (pr z).1 ∨ c = (pr z).2)).map b).Pairwise fun x y => ¬ SameBlock P x y
  /-- every new site is connected with a partner -/
  connected : ∀ x, x ∉ O → ∃ z ∈ Z, Relation.ReflTransGen (Linked P Λ) x (b z)
  /-- all threads of a class can be finished, together with those that wait at any part of `Z` -/
  run : ∀ (c : Fin 5) (D : List (Fin n)) (Q : List (Thread n)), D.Nodup → (∀ z ∈ D, z ∈ Z) → Waiting pr b c D Q →
    ∀ f, ∃ k f', k + 4 * Z.length ≤ 16 * newBlocks P O ∧ Run ⟨T c ++ Q, none, f⟩ W' k ⟨[], none, f'⟩

/-- **The rest of a window.** Let `O` be a union of blocks to which all sites are connected. There are an order of
reading and sites `Z` of `O`, on which the order still acts, with the following property. If two different classes are
given at each site of `Z`, there are links between the new blocks, in five classes, that connect every new block with
the partner of a site in `Z`, and the threads of these links can be finished together with threads that wait at the
sites `Z`. -/
theorem exists_frontier (P : List (Finset (Fin n))) (hP : ValidP P) (W : List (Edge n)) (O : Finset (Fin n))
    (hO : ∀ B ∈ P, B ⊆ O ∨ Disjoint B O) (hW : ∀ x, ∃ o ∈ O, Relation.ReflTransGen (Adjacent P W) x o) :
    ∃ W' Z, Reorder W W' ∧ Z.Nodup ∧ (∀ z ∈ Z, z ∈ O ∧ Touched W' z) ∧
      ∀ pr : Fin n → Fin 5 × Fin 5, (∀ z, (pr z).1 ≠ (pr z).2) → ∃ b Λ T, Frontier P O W' Z pr b Λ T := by
  sorry

/-! ## From the rest of a window to a window -/

theorem SameBlock.symm {P : List (Finset (Fin n))} {x y : Fin n} (h : SameBlock P x y) : SameBlock P y x := by
  obtain ⟨B, hB, hx, hy⟩ := h
  exact ⟨B, hB, hy, hx⟩

/-- Two blocks with a common site are equal. -/
theorem ValidP.eq_of_mem {P : List (Finset (Fin n))} (hP : ValidP P) {A B : Finset (Fin n)} (hA : A ∈ P) (hB : B ∈ P)
    {x : Fin n} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.1 (hP.disjoint_of_ne hA hB h) hxA hxB

theorem linked_symm {P : List (Finset (Fin n))} {Λ : Fin 5 → List (Edge n)} :
    ∀ x y, Linked P Λ x y → Linked P Λ y x := by
  rintro x y (h | ⟨c, l, hl, h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨c, l, hl, h.elim (fun h' => Or.inr ⟨h'.2, h'.1⟩) fun h' => Or.inl ⟨h'.2, h'.1⟩⟩

theorem Linked.mono {P : List (Finset (Fin n))} {Λ Λ' : Fin 5 → List (Edge n)} (h : ∀ c, ∀ l ∈ Λ c, l ∈ Λ' c)
    (x y : Fin n) (hxy : Linked P Λ x y) : Linked P Λ' x y :=
  hxy.imp id fun ⟨c, l, hl, h'⟩ => ⟨c, l, h c l hl, h'⟩

theorem linked_path_symm {P : List (Finset (Fin n))} {Λ : Fin 5 → List (Edge n)} {x y : Fin n}
    (h : Relation.ReflTransGen (Linked P Λ) x y) : Relation.ReflTransGen (Linked P Λ) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h1 ih => exact .head (linked_symm _ _ h1) ih

theorem linked_path_mono {P : List (Finset (Fin n))} {Λ Λ' : Fin 5 → List (Edge n)} (h : ∀ c, ∀ l ∈ Λ c, l ∈ Λ' c)
    {x y : Fin n} (hxy : Relation.ReflTransGen (Linked P Λ) x y) : Relation.ReflTransGen (Linked P Λ') x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ h1 ih => exact ih.tail (Linked.mono h _ _ h1)

/-- The two sites of each link of a class, in the order of the links. -/
def linkEnds (c : List (Edge n)) : List (Fin n) := c.flatMap fun l => [l.1.1, l.1.2]

/-- The sites of the links are on the threads. -/
theorem mem_threadSites_of_mem_linkEnds {P : List (Finset (Fin n))} {c : List (Edge n)} {T : List (Thread n)}
    (h : List.Forall₂ (StartsAs P) c T) {x : Fin n} (hx : x ∈ linkEnds c) : x ∈ threadSites T := by
  induction h with
  | nil => exact hx
  | @cons l θ c T h1 _ ih =>
    obtain ⟨-, w, -, hw⟩ := h1
    have hx' : x ∈ [l.1.1, l.1.2] ++ linkEnds c := hx
    change x ∈ θ.sites ++ threadSites T
    rcases List.mem_append.1 hx' with h2 | h2
    · refine List.mem_append_left _ ?_
      rw [hw]
      rcases List.mem_cons.1 h2 with rfl | h3
      · exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.1 h3
        simp
    · exact List.mem_append_right _ (ih h2)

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

/-- **The links at the sites of one block**: `L` are the links of each class, `D` their sites in the block, `Q` their
threads. The classes are 0 and 1. -/
structure SideLinks (P : List (Finset (Fin n))) (b : Fin n → Fin n) (Z : List (Fin n)) (L : Fin 5 → List (Edge n))
    (D : Fin 5 → List (Fin n)) (Q : Fin 5 → List (Thread n)) : Prop where
  waiting : ∀ c, Waiting (fun _ => (0, 1)) b c (D c) (Q c)
  sublist : ∀ c, (D c).Sublist Z
  classes : ∀ c, ∀ x ∈ D c, c = 0 ∨ c = 1
  start : ∀ c, List.Forall₂ (StartsAs P) (L c) (Q c)
  sites : ∀ c, (threadSites (Q c)).Perm (D c ++ (D c).map b)

/-- The links between neighbours in the list `z :: Z`, in two classes in turn. The first of them has the class `a`. -/
theorem exists_sideLinks_chain {P : List (Finset (Fin n))} {b : Fin n → Fin n} {O : Finset (Fin n)} (hO : O ∈ P)
    (Z : List (Fin n)) : ∀ (z : Fin n) (a a' : Fin 5), a ≠ a' → (a = 0 ∨ a = 1) → (a' = 0 ∨ a' = 1) →
      (z :: Z).Nodup → (∀ x ∈ z :: Z, x ∈ O) → (z :: Z).Pairwise (fun x y => b x ≠ b y) →
        ∃ L D Q, SideLinks P b (z :: Z) L D Q ∧ z ∉ D a' ∧ (∀ c, linkEnds (L c) = (D c).map b) ∧
          ∀ x ∈ z :: Z, Relation.ReflTransGen (Linked P L) (b x) (b z) := by
  induction Z with
  | nil =>
    intro z a a' _ _ _ _ _ _
    refine ⟨fun _ => [], fun _ => [], fun _ => [], ⟨fun _ => .nil, fun _ => List.nil_sublist _, ?_, fun _ => .nil,
      fun _ => .refl _⟩, List.not_mem_nil, fun _ => rfl, ?_⟩
    · intro c x hx
      exact (List.not_mem_nil hx).elim
    · intro x hx
      obtain rfl := List.mem_singleton.1 hx
      exact .refl
  | cons z' Z ih =>
    intro z a a' haa ha ha' hZ hZO hb
    obtain ⟨L, D, Q, h, hz', hends, hcon⟩ := ih z' a' a haa.symm ha' ha (List.nodup_cons.1 hZ).2
      (fun x hx => hZO x (List.mem_cons_of_mem _ hx)) (List.pairwise_cons.1 hb).2
    have hne : b z ≠ b z' := (List.pairwise_cons.1 hb).1 z' List.mem_cons_self
    have hsub : ∀ c, (D c).Sublist (z :: z' :: Z) := fun c => (h.sublist c).cons z
    have hsub' : (D a).Sublist Z := by
      rcases List.sublist_cons_iff.1 (h.sublist a) with h1 | ⟨r, hr, -⟩
      · exact h1
      · exact (hz' (hr ▸ List.mem_cons_self)).elim
    refine ⟨Function.update L a (⟨(b z, b z'), hne⟩ :: L a), Function.update D a (z :: z' :: D a),
      Function.update Q a (⟨0, [b z, z, z', b z']⟩ :: Q a), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        exact .two (by norm_num) ha ha (h.waiting c)
      · simpa only [Function.update_of_ne hc] using h.waiting c
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        exact (hsub'.cons_cons z').cons_cons z
      · simpa only [Function.update_of_ne hc] using hsub c
    · intro c x hx
      rcases eq_or_ne c a with rfl | hc
      · exact ha
      · rw [Function.update_of_ne hc] at hx
        exact h.classes c x hx
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        exact .cons ⟨rfl, [z, z'], .cons ⟨O, hO, hZO z (by simp), hZO z' (by simp)⟩ .nil, rfl⟩ (h.start c)
      · simpa only [Function.update_of_ne hc] using h.start c
    · intro c
      rcases eq_or_ne c a with rfl | hc
      · simp only [Function.update_self]
        change ([b z, z, z', b z'] ++ threadSites (Q c)).Perm (z :: z' :: (D c ++ (b z :: b z' :: (D c).map b)))
        refine ((List.Perm.refl [b z, z, z', b z']).append (h.sites c)).trans ?_
        have h1 : (b z :: b z' :: (D c ++ (D c).map b)).Perm (D c ++ (b z :: b z' :: (D c).map b)) :=
          ((List.perm_middle (a := b z) (l₁ := D c)).trans ((List.perm_middle (a := b z') (l₁ := D c)).cons _)).symm
        refine List.Perm.trans ?_ ((h1.cons z').cons z)
        change (b z :: z :: z' :: b z' :: (D c ++ (D c).map b)).Perm _
        exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons z)
      · simpa only [Function.update_of_ne hc] using h.sites c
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

/-- The links between a block `O`, the first site `z` of a list, the second one, and so on. -/
theorem exists_sideLinks {P : List (Finset (Fin n))} {b : Fin n → Fin n} {O : Finset (Fin n)} (hO : O ∈ P)
    (Z : List (Fin n)) (hZ : Z.Nodup) (hZO : ∀ x ∈ Z, x ∈ O) (hbO : ∀ x ∈ Z, b x ∉ O)
    (hb : Z.Pairwise fun x y => b x ≠ b y) :
    ∃ L D Q, SideLinks P b Z L D Q ∧
      (∀ c, linkEnds (L c) = (D c).map b ∨ ∃ z ∈ Z, linkEnds (L c) = z :: (D c).map b) ∧
        ∀ x ∈ Z, ∃ o ∈ O, Relation.ReflTransGen (Linked P L) (b x) o := by
  rcases Z with _ | ⟨z, Z⟩
  · refine ⟨fun _ => [], fun _ => [], fun _ => [], ⟨fun _ => .nil, fun _ => List.nil_sublist _, ?_, fun _ => .nil,
      fun _ => .refl _⟩, fun _ => Or.inl rfl, ?_⟩
    · intro c x hx
      exact (List.not_mem_nil hx).elim
    · intro x hx
      exact (List.not_mem_nil hx).elim
  obtain ⟨L, D, Q, h, hz, hends, hcon⟩ := exists_sideLinks_chain (b := b) hO Z z 0 1 (by decide) (Or.inl rfl)
    (Or.inr rfl) hZ hZO hb
  have hzO : z ∈ O := hZO z List.mem_cons_self
  have hne : z ≠ b z := fun h' => hbO z List.mem_cons_self (h' ▸ hzO)
  have hsub' : (D 1).Sublist Z := by
    rcases List.sublist_cons_iff.1 (h.sublist 1) with h1 | ⟨r, hr, -⟩
    · exact h1
    · exact (hz (hr ▸ List.mem_cons_self)).elim
  refine ⟨Function.update L 1 (⟨(z, b z), hne⟩ :: L 1), Function.update D 1 (z :: D 1),
    Function.update Q 1 (⟨0, [z, b z]⟩ :: Q 1), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c
    rcases eq_or_ne c 1 with rfl | hc
    · simp only [Function.update_self]
      exact .one (by norm_num) (Or.inr rfl) (h.waiting 1)
    · simpa only [Function.update_of_ne hc] using h.waiting c
  · intro c
    rcases eq_or_ne c 1 with rfl | hc
    · simp only [Function.update_self]
      exact hsub'.cons_cons z
    · simpa only [Function.update_of_ne hc] using h.sublist c
  · intro c x hx
    rcases eq_or_ne c 1 with rfl | hc
    · exact Or.inr rfl
    · rw [Function.update_of_ne hc] at hx
      exact h.classes c x hx
  · intro c
    rcases eq_or_ne c 1 with rfl | hc
    · simp only [Function.update_self]
      exact .cons ⟨rfl, [], .nil, rfl⟩ (h.start 1)
    · simpa only [Function.update_of_ne hc] using h.start c
  · intro c
    rcases eq_or_ne c 1 with rfl | hc
    · simp only [Function.update_self]
      change ([z, b z] ++ threadSites (Q 1)).Perm (z :: (D 1 ++ (b z :: (D 1).map b)))
      have h1 : (b z :: (D 1 ++ (D 1).map b)).Perm (D 1 ++ (b z :: (D 1).map b)) := List.perm_middle.symm
      exact ((List.Perm.refl [z, b z]).append (h.sites 1)).trans (h1.cons z)
    · simpa only [Function.update_of_ne hc] using h.sites c
  · intro c
    rcases eq_or_ne c 1 with rfl | hc
    · refine Or.inr ⟨z, List.mem_cons_self, ?_⟩
      simp only [Function.update_self]
      change [z, b z] ++ linkEnds (L 1) = z :: b z :: (D 1).map b
      rw [hends 1]
      rfl
    · refine Or.inl ?_
      simpa only [Function.update_of_ne hc] using hends c
  · intro x hx
    refine ⟨z, hzO, (linked_path_mono (fun c l hl => ?_) (hcon x hx)).tail
      (Or.inr ⟨1, ⟨(z, b z), hne⟩, by simp, Or.inr ⟨rfl, rfl⟩⟩)⟩
    rcases eq_or_ne c 1 with rfl | hc
    · simpa only [Function.update_self] using List.mem_cons_of_mem _ hl
    · simpa only [Function.update_of_ne hc] using hl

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
  obtain ⟨L, D, Q, h, hends, hcon⟩ := exists_sideLinks hO Z hZ (fun z hz => (hZO z hz).1) F.partner hbb
  have hD : ∀ c, (D c).Sublist (Z.filter fun _ => decide (c = 0 ∨ c = 1)) := fun c => by
    rcases h1 : D c with _ | ⟨x, r⟩
    · exact List.nil_sublist _
    · rw [hZc c (h.classes c x (h1 ▸ List.mem_cons_self)), ← h1]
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
    rcases hends c with h3 | ⟨z, hz, h3⟩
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
        · exact hΛO c x hx (hsame hzO hxy.symm)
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
    have hQ : (threadSites (Q c)).Nodup := (h.sites c).nodup_iff.2 (List.nodup_append.2 ⟨hDn, hbD,
      fun x hx y hy hxy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact F.partner z (hDZ c z hz) (hxy ▸ (hZO x (hDZ c x hx)).1)⟩)
    rw [hT]
    refine List.nodup_append.2 ⟨(F.start c).2, hQ, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_append.1 ((h.sites c).mem_iff.1 hy) with h1 | h1
    · exact F.new c x hx (hZO x (hDZ c x h1)).1
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
      exact F.fresh c z (hDZ c z hz) (h.classes c z hz) hx
  · have h1 := F.size c
    have h2 : (threadSites (Q c)).length = (D c).length + (D c).length := by
      rw [(h.sites c).length_eq, List.length_append, List.length_map]
    have h3 := (h.sublist c).length_le
    have h4 : newBlocks P O ≤ nBlocks P := List.countP_mono_left fun B _ hB => by
      simp only [decide_eq_true_eq] at hB ⊢
      rintro rfl
      exact hB (Finset.empty_subset _)
    rw [hT, List.length_append, h2]
    omega

end StrongKDesign

end
