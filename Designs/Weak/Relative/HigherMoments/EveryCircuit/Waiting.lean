import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingOrder

/-!
# What the rest of a window provides: definitions

The links of a window are found step by step. After some blocks have been joined, a part of the window has been read,
and threads wait at sites of the joined blocks for the rest of the window. This file defines such threads and what the
rest of the window provides for them. No operator occurs.

## Main definitions and results

* `Waiting`: threads that wait at sites of the part already read. `Waiting.sites_perm`: their sites.
  `Waiting.extract`: the thread that waits at a given site.
* `Frontier`: links between the other blocks, and readings that finish their threads together with those that wait.
* `Linked`, `linkEnds`: the graph of the links and the blocks, and the sites of a list of links.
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

/-! ## Blocks and links -/

theorem SameBlock.refl {P : List (Finset (Fin n))} (hP : ValidP P) (x : Fin n) : SameBlock P x x :=
  (hP.2 x).imp fun _ hB => ⟨hB.1, hB.2, hB.2⟩

theorem SameBlock.swap {P : List (Finset (Fin n))} {x y : Fin n} (h : SameBlock P x y) : SameBlock P y x := by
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
  · exact Or.inl h.swap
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

theorem SameBlock.trans {P : List (Finset (Fin n))} (hP : ValidP P) {x y z : Fin n} (h : SameBlock P x y)
    (h' : SameBlock P y z) : SameBlock P x z := by
  obtain ⟨B, hB, hx, hy⟩ := h
  obtain ⟨C, hC, hy', hz⟩ := h'
  obtain rfl := hP.eq_of_mem hB hC hy hy'
  exact ⟨B, hB, hx, hz⟩

theorem linkEnds_append (c c' : List (Edge n)) : linkEnds (c ++ c') = linkEnds c ++ linkEnds c' := List.flatMap_append

theorem threadSites_append (T T' : List (Thread n)) : threadSites (T ++ T') = threadSites T ++ threadSites T' :=
  List.flatMap_append

/-! ## Reading without a gate -/

/-- A step without gate and without event before a run. -/
theorem Run.free_trans {s s' s'' : Reading n} {W : List (Edge n)} {k : ℕ} (h : Run s [] 0 s') (h' : Run s' W k s'') :
    Run s W k s'' := by simpa using h.trans h'

/-- A step without gate and without event after a run. -/
theorem Run.trans_free {s s' s'' : Reading n} {W : List (Edge n)} {k : ℕ} (h : Run s W k s') (h' : Run s' [] 0 s'') :
    Run s W k s'' := by simpa using h.trans h'

theorem Run.of_perm {T T' : List (Thread n)} (h : T.Perm T') (m : Option (Fin n)) (f : Option (Edge n)) :
    Run ⟨T, m, f⟩ [] 0 ⟨T', m, f⟩ := (Instr.perm h).run

/-- The first thread is followed in the other direction. -/
theorem Run.flip_head {T : List (Thread n)} {l : ℕ} {s s' : List (Fin n)} (h : s.reverse = s') (m : Option (Fin n))
    (f : Option (Edge n)) : Run ⟨⟨l, s⟩ :: T, m, f⟩ [] 0 ⟨⟨l, s'⟩ :: T, m, f⟩ := by
  subst h
  exact (Instr.flip (T₁ := []) (T₂ := T)).run

/-- The first thread is finished. -/
theorem Run.drop_head {T : List (Thread n)} {l : ℕ} (m : Option (Fin n)) (f : Option (Edge n)) :
    Run ⟨⟨l, []⟩ :: T, m, f⟩ [] 0 ⟨T, m, f⟩ := (Instr.drop (T₁ := []) (T₂ := T)).run

/-! ## Threads that wait -/

namespace Waiting

variable {pr pr' : Fin n → Fin 5 × Fin 5} {b b' : Fin n → Fin n} {c : Fin 5} {D D' : List (Fin n)}
  {Q Q' : List (Thread n)}

theorem append (h : Waiting pr b c D Q) (h' : Waiting pr b c D' Q') : Waiting pr b c (D ++ D') (Q ++ Q') := by
  induction h with
  | nil => exact h'
  | one hi hz _ ih => exact .one hi hz ih
  | two hi hz hz' _ ih => exact .two hi hz hz' ih

/-- Only the classes and the partners of the sites of `D` matter. -/
theorem congr (h : Waiting pr b c D Q) (hpr : ∀ z ∈ D, pr' z = pr z) (hb : ∀ z ∈ D, b' z = b z) :
    Waiting pr' b' c D Q := by
  induction h with
  | nil => exact .nil
  | @one D T z i hi hz _ ih =>
    rw [← hb z List.mem_cons_self]
    exact .one hi (by rwa [hpr z List.mem_cons_self])
      (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) fun x hx => hb x (List.mem_cons_of_mem _ hx))
  | @two D T z z' i hi hz hz' _ ih =>
    have h1 : z' ∈ z :: z' :: D := List.mem_cons_of_mem _ List.mem_cons_self
    rw [← hb z List.mem_cons_self, ← hb z' h1]
    exact .two hi (by rwa [hpr z List.mem_cons_self]) (by rwa [hpr z' h1])
      (ih (fun x hx => hpr x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        fun x hx => hb x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

theorem mem_class (h : Waiting pr b c D Q) : ∀ z ∈ D, c = (pr z).1 ∨ c = (pr z).2 := by
  induction h with
  | nil => simp
  | one _ hz _ ih => exact List.forall_mem_cons.2 ⟨hz, ih⟩
  | two _ hz hz' _ ih => exact List.forall_mem_cons.2 ⟨hz, List.forall_mem_cons.2 ⟨hz', ih⟩⟩

theorem eq_nil (h : Waiting pr b c [] Q) : Q = [] := by
  cases h
  rfl

/-- The sites of the threads that wait at `D` are `D` and the partners. -/
theorem sites_perm (h : Waiting pr b c D Q) : (threadSites Q).Perm (D ++ D.map b) := by
  induction h with
  | nil => exact .refl _
  | @one D T z i _ _ _ ih =>
    change ([z, b z] ++ threadSites T).Perm _
    refine (ih.append_left _).trans (List.perm_iff_count.2 fun x => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil, List.map_cons]
    omega
  | @two D T z z' i _ _ _ _ ih =>
    change ([b z, z, z', b z'] ++ threadSites T).Perm _
    refine (ih.append_left _).trans (List.perm_iff_count.2 fun x => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil, List.map_cons]
    omega

theorem mem_sites (h : Waiting pr b c D Q) {x : Fin n} (hx : x ∈ threadSites Q) : x ∈ D ∨ ∃ z ∈ D, x = b z := by
  rcases List.mem_append.1 (h.sites_perm.mem_iff.1 hx) with h1 | h1
  · exact Or.inl h1
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
    exact Or.inr ⟨z, hz, rfl⟩

/-- **The thread that waits at the site `u`.** It is `[u, b u]` or, in one of the two directions, `[b z, z, u, b u]`.
The rest `[z, b z]` or `[]` is called `t`, and `D₀` contains `z` if there is this site. -/
theorem extract (h : Waiting pr b c D Q) {u : Fin n} (hu : u ∈ D) : ∃ i t D₀ D' Q', i < 3 ∧
    (Q.Perm (⟨i, t.reverse ++ [u, b u]⟩ :: Q') ∨ Q.Perm (⟨i, [b u, u] ++ t⟩ :: Q')) ∧ D.Perm (u :: (D₀ ++ D')) ∧
      Waiting pr b c D' Q' ∧ (t = [] ∧ D₀ = [] ∨ ∃ z, t = [z, b z] ∧ D₀ = [z] ∧ i ≤ 1) := by
  induction h with
  | nil => exact (List.not_mem_nil hu).elim
  | @one D T z i hi hz h ih =>
    by_cases huz : u = z
    · subst huz
      exact ⟨i, [], [], D, T, by omega, Or.inl (.refl _), .refl _, h, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨j, t, D₀, D', Q', hj, hQ, hD, h', ht⟩ := ih ((List.mem_cons.1 hu).resolve_left huz)
      refine ⟨j, t, D₀, z :: D', ⟨i, [z, b z]⟩ :: Q', hj, ?_, ?_, .one hi hz h', ht⟩
      · exact hQ.imp (fun h => (h.cons _).trans (.swap _ _ _)) fun h => (h.cons _).trans (.swap _ _ _)
      · refine (hD.cons z).trans ((List.Perm.swap _ _ _).trans (.cons _ ?_))
        exact List.perm_middle.symm
  | @two D T z z' i hi hz hz' h ih =>
    by_cases huz : u = z
    · subst huz
      exact ⟨i, [z', b z'], [z'], D, T, by omega, Or.inr (.refl _), .refl _, h, Or.inr ⟨z', rfl, rfl, hi⟩⟩
    by_cases huz' : u = z'
    · subst huz'
      exact ⟨i, [z, b z], [z], D, T, by omega, Or.inl (.refl _), .swap _ _ _, h, Or.inr ⟨z, rfl, rfl, hi⟩⟩
    · obtain ⟨j, t, D₀, D', Q', hj, hQ, hD, h', ht⟩ :=
        ih ((List.mem_cons.1 ((List.mem_cons.1 hu).resolve_left huz)).resolve_left huz')
      refine ⟨j, t, D₀, z :: z' :: D', ⟨i, [b z, z, z', b z']⟩ :: Q', hj, ?_, ?_, .two hi hz hz' h', ht⟩
      · exact hQ.imp (fun h => (h.cons _).trans (.swap _ _ _)) fun h => (h.cons _).trans (.swap _ _ _)
      · refine List.perm_iff_count.2 fun x => ?_
        have h1 := List.perm_iff_count.1 hD x
        simp only [List.count_append, List.count_cons] at h1 ⊢
        omega

end Waiting

end StrongKDesign

end
