import Designs.Weak.Relative.HigherMoments.EveryCircuit.Reorder

/-!
# Reading a tour with an open end

A tour is a list of stations, each with a class. Two neighbours of the tour are joined by a thread, which consists of a
piece at the first and a piece at the second station; its class is that of the second station. This file shows how the
runs for two parts of the gates are put together to runs for all gates. The order of the gates and the tours are
constructed in `ReadingOrder`.

For the induction the tour has two open ends: in the class `α` a thread may lead from outside to the first station, and
in the class `β` a thread may lead from the last station to the outside. Both are followed to the site `u`, which moves
at the end.

## Main definitions and results

* `links`, `headOf`, `lastOf`: the threads between neighbours, the piece at the first and at the last station.
* `TourRun`: the runs for a tour, without open end (`closed`), with an open left end (`left`) and with an open right end
  (`right`). A run has at most `4 |w| - 3` events.
* **`TourRun.append`**: first the gates `p₁` with a tour that ends at `u`, then the gates `p₂` with a tour that starts
  at `v`, then a gate `{u, v}`. `TourRun.before`, `TourRun.after`: the same if one of the tours is empty.
* `TourRun.exit`, `TourRun.single_exit`: a station at the end of the tour where a thread goes out at `v`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {ι : Type*}

/-! ## Lists of threads -/

/-- The list of sites as threads of the level `l`. -/
def atLevel (l : ℕ) (T : List (List (Fin n))) : List (Thread n) := T.map fun s => ⟨l, s⟩

theorem atLevel_nil (l : ℕ) : atLevel l ([] : List (List (Fin n))) = [] := rfl

theorem atLevel_cons (l : ℕ) (s : List (Fin n)) (T : List (List (Fin n))) :
    atLevel l (s :: T) = ⟨l, s⟩ :: atLevel l T := rfl

theorem atLevel_append (l : ℕ) (T T' : List (List (Fin n))) : atLevel l (T ++ T') = atLevel l T ++ atLevel l T' :=
  List.map_append

private theorem threadSites_append (T T' : List (Thread n)) : threadSites (T ++ T') = threadSites T ++ threadSites T' :=
  List.flatMap_append

private theorem threadSites_cons (t : Thread n) (T : List (Thread n)) :
    threadSites (t :: T) = t.sites ++ threadSites T :=
  List.flatMap_cons

private theorem threadSites_atLevel (l : ℕ) (T : List (List (Fin n))) : threadSites (atLevel l T) = T.flatten := by
  induction T with
  | nil => rfl
  | cons s T ih => rw [atLevel_cons, threadSites_cons, ih, List.flatten_cons]

/-- Two lists of threads that differ by the order. -/
local macro "perm_lists" : tactic => `(tactic| (
  try simp only [atLevel_append, atLevel_cons, atLevel_nil, List.nil_append, List.cons_append, List.append_assoc]
  first
  | exact List.Perm.refl _
  | (rw [← Multiset.coe_eq_coe]
     simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
     abel)))

/-- The sites of a list of threads have a property, by the hypotheses for its parts. -/
local macro "by_parts" : tactic => `(tactic| (
  intro x hx
  try simp only [threadSites_append, threadSites_cons, threadSites_atLevel, List.nil_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  grind))

/-! ## Runs that are continued by one instruction -/

section Runs

variable {s s' s'' : Reading n} {W : List (Edge n)} {k c l : ℕ} {T T' : List (Thread n)} {U V : List (Fin n)}
  {m : Option (Fin n)} {f : Option (Edge n)} {e : Edge n} {x y : Fin n}

theorem Run.snoc (h : Run s W k s') (h' : Instr s' [] c s'') : Run s W (k + c) s'' := by
  have h2 := h.trans h'.run
  rwa [List.nil_append, Nat.add_comm c k] at h2

theorem Run.snoc_gate (h : Run s W k s') (h' : Instr s' [e] c s'') : Run s (e :: W) (k + c) s'' := by
  have h2 := h.trans h'.run
  rwa [List.singleton_append, Nat.add_comm c k] at h2

theorem Run.perm_end (h : Run s W k ⟨T, m, f⟩) (hp : T.Perm T') : Run s W k ⟨T', m, f⟩ := h.snoc (.perm hp)

theorem Run.perm_start (h : Run ⟨T', m, f⟩ W k s) (hp : T.Perm T') : Run ⟨T, m, f⟩ W k s := by
  have h2 := (Instr.perm (m := m) (f := f) hp).run.trans h
  rwa [List.append_nil] at h2

theorem Run.rest_end (h : Run s W k ⟨T, some x, f⟩) : Run s W (k + 1) ⟨T, none, none⟩ := h.snoc .rest

theorem Run.pick_end (h : Run s W k ⟨T, none, f⟩) (hx : x ∈ threadSites T) : Run s W k ⟨T, some x, f⟩ :=
  h.snoc (.pick hx)

theorem Run.slide_end (h : Run s W k ⟨⟨l, U ++ x :: V⟩ :: T, some x, some e⟩) (he : IsGate e x y)
    (hy : y ∉ threadSites (⟨l, U ++ x :: V⟩ :: T)) : Run s W k ⟨⟨l, U ++ y :: V⟩ :: T, some y, some e⟩ :=
  h.snoc (.slide (T₁ := []) he hy)

theorem Run.meet_end (h : Run s W k ⟨⟨l, U ++ x :: y :: V⟩ :: T, none, f⟩) (he : IsGate e x y) (hU : Even U.length)
    (hl : l < 3) : Run s (e :: W) (k + 1) ⟨⟨l + 1, U ++ V⟩ :: T, none, some e⟩ :=
  h.snoc_gate (.meet (T₁ := []) he hU hl)

theorem Run.turn_end (h : Run s W k ⟨⟨l, U ++ V⟩ :: T, none, some e⟩) (he : IsGate e x y) (hU : Odd U.length)
    (hx : x ∉ threadSites (⟨l, U ++ V⟩ :: T)) (hy : y ∉ threadSites (⟨l, U ++ V⟩ :: T)) :
    Run s W (k + 1) ⟨⟨l, U ++ x :: y :: V⟩ :: T, none, none⟩ :=
  h.snoc (.turn (T₁ := []) he hU hx hy)

theorem Run.lift_end (h : Run s W k ⟨⟨l, U⟩ :: T, m, f⟩) (hl : l < 3) : Run s W k ⟨⟨l + 1, U⟩ :: T, m, f⟩ :=
  h.snoc (.lift (T₁ := []) (Nat.le_succ l) hl)

theorem Run.gate_end (h : Run s W k ⟨T, m, f⟩) (he : IsGate e x y) (hx : x ∈ threadSites T → m = some x)
    (hy : y ∈ threadSites T → m = some y) : Run s (e :: W) k ⟨T, m, some e⟩ := by
  refine h.snoc_gate (.pass fun z hz hzT => ?_)
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with h3 | h3 <;> subst h1 h2 h3
  · exact hx hzT
  · exact hy hzT
  · exact hy hzT
  · exact hx hzT

end Runs

theorem IsGate.symm {e : Edge n} {x y : Fin n} (h : IsGate e x y) : IsGate e y x :=
  h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

theorem IsGate.ne {e : Edge n} {x y : Fin n} (h : IsGate e x y) : x ≠ y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact e.2
  · exact e.2.symm

theorem IsGate.onGate_iff {e : Edge n} {x y : Fin n} (h : IsGate e x y) (z : Fin n) :
    OnGate e z ↔ z = x ∨ z = y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact Iff.rfl
  · exact or_comm

theorem touched_append {p q : List (Edge n)} {x : Fin n} : Touched (p ++ q) x ↔ Touched p x ∨ Touched q x := by
  simp only [Touched, List.mem_append, or_and_right, exists_or]

theorem touched_cons {e : Edge n} {p : List (Edge n)} {x : Fin n} : Touched (e :: p) x ↔ OnGate e x ∨ Touched p x := by
  simp only [Touched, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- The sites touched by the gates of both readings and by the last gate. -/
theorem touched_join {g : Edge n} {p₁ p₂ : List (Edge n)} {u v : Fin n} (hg : IsGate g u v) (x : Fin n) :
    Touched (g :: (p₂ ++ p₁)) x ↔ (x = u ∨ x = v) ∨ Touched p₂ x ∨ Touched p₁ x := by
  rw [touched_cons, touched_append, hg.onGate_iff]

/-! ## The threads of a tour -/

/-- The threads of the class `c` between neighbours, where `R` are the right pieces and `L` the left pieces. -/
def links (R L : ι → List (Fin n)) (c : Fin 3) : List (Fin 3 × ι) → List (List (Fin n))
  | [] => []
  | [_] => []
  | i :: j :: w => (if j.1 = c then [R i.2 ++ L j.2] else []) ++ links R L c (j :: w)

/-- The left piece of the first station. -/
def headOf (L : ι → List (Fin n)) : List (Fin 3 × ι) → List (Fin n)
  | [] => []
  | i :: _ => L i.2

/-- The right piece of the last station. -/
def lastOf (R : ι → List (Fin n)) : List (Fin 3 × ι) → List (Fin n)
  | [] => []
  | [i] => R i.2
  | _ :: j :: w => lastOf R (j :: w)

section Lists

variable {R L : ι → List (Fin n)} {c δ : Fin 3} {w w₁ w₂ : List (Fin 3 × ι)}

theorem headOf_append (h : w₁ ≠ []) : headOf L (w₁ ++ w₂) = headOf L w₁ := by
  cases w₁ with
  | nil => exact (h rfl).elim
  | cons i w => rfl

theorem lastOf_append (h : w₂ ≠ []) : lastOf R (w₁ ++ w₂) = lastOf R w₂ := by
  induction w₁ with
  | nil => rfl
  | cons i w ih =>
    rw [List.cons_append, ← ih]
    cases h' : w ++ w₂ with
    | nil => exact (h (List.append_eq_nil_iff.1 h').2).elim
    | cons j t => rfl

theorem links_append (h₁ : w₁ ≠ []) (h₂ : (w₂.map Prod.fst).head? = some δ) :
    links R L c (w₁ ++ w₂) =
      links R L c w₁ ++ ((if δ = c then [lastOf R w₁ ++ headOf L w₂] else []) ++ links R L c w₂) := by
  induction w₁ with
  | nil => exact (h₁ rfl).elim
  | cons i w ih =>
    cases w with
    | nil =>
      cases w₂ with
      | nil => simp at h₂
      | cons j t =>
        have h3 : j.1 = δ := by simpa using h₂
        subst h3
        rfl
    | cons j t =>
      have h3 := ih (by simp)
      change _ ++ links R L c ((j :: t) ++ w₂) = (_ ++ links R L c (j :: t)) ++ _
      rw [h3, List.append_assoc]
      rfl

theorem links_append_of_ne (h₁ : w₁ ≠ []) (h₂ : (w₂.map Prod.fst).head? = some δ) (h : δ ≠ c) :
    links R L c (w₁ ++ w₂) = links R L c w₁ ++ links R L c w₂ := by
  rw [links_append h₁ h₂, ite_eq_right h, List.nil_append]

theorem links_append_self (h₁ : w₁ ≠ []) (h₂ : (w₂.map Prod.fst).head? = some δ) :
    links R L δ (w₁ ++ w₂) = links R L δ w₁ ++ ((lastOf R w₁ ++ headOf L w₂) :: links R L δ w₂) := by
  rw [links_append h₁ h₂, ite_eq_left rfl, List.singleton_append]

variable {Q : Fin n → Prop}

theorem headOf_sites (h : ∀ s ∈ w, ∀ x, x ∈ L s.2 ∨ x ∈ R s.2 → Q x) : ∀ x ∈ headOf L w, Q x := by
  cases w with
  | nil => exact fun x hx => (List.not_mem_nil hx).elim
  | cons i w => exact fun x hx => h i (by simp) x (Or.inl hx)

theorem lastOf_of_forall {P : List (Fin n) → Prop} (h0 : P []) : ∀ {w : List (Fin 3 × ι)},
    (∀ s ∈ w, P (R s.2)) → P (lastOf R w)
  | [], _ => h0
  | [i], h => h i (by simp)
  | _ :: j :: w, h => lastOf_of_forall (w := j :: w) h0 fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem lastOf_sites (h : ∀ s ∈ w, ∀ x, x ∈ L s.2 ∨ x ∈ R s.2 → Q x) : ∀ x ∈ lastOf R w, Q x :=
  lastOf_of_forall (P := fun t => ∀ x ∈ t, Q x) (fun _ hx => (List.not_mem_nil hx).elim)
    fun s hs x hx => h s hs x (Or.inr hx)

theorem links_sites : ∀ {w : List (Fin 3 × ι)}, (∀ s ∈ w, ∀ x, x ∈ L s.2 ∨ x ∈ R s.2 → Q x) →
    ∀ (c : Fin 3), ∀ x ∈ (links R L c w).flatten, Q x
  | [], _, _, _, hx => (List.not_mem_nil hx).elim
  | [_], _, _, _, hx => (List.not_mem_nil hx).elim
  | i :: j :: w, h, c, x, hx => by
    change x ∈ (_ ++ links R L c (j :: w)).flatten at hx
    rw [List.flatten_append, List.mem_append] at hx
    rcases hx with hx | hx
    · split_ifs at hx
      · rw [List.flatten_singleton, List.mem_append] at hx
        exact hx.elim (fun h' => h i (by simp) x (Or.inr h')) fun h' => h j (by simp) x (Or.inl h')
      · exact (List.not_mem_nil hx).elim
    · exact links_sites (w := j :: w) (fun s hs => h s (List.mem_cons_of_mem _ hs)) c x hx

end Lists

/-! ## Runs for a tour -/

/-- **The runs for a tour `w`** through the gates `p`. Before the reading the pieces at the stations are `R` and `L`,
and afterwards `R'` and `L'`. A thread at an open end is followed to the site `u`, which moves then. The last gate has
the property `J` afterwards. All other threads `F` rest. -/
structure TourRun (R L R' L' : ι → List (Fin n)) (p : List (Edge n)) (u : Fin n) (w : List (Fin 3 × ι)) (α β : Fin 3)
    (J : Option (Edge n) → Prop) : Prop where
  /-- no open end -/
  closed : ∀ (c : Fin 3) (F : List (Thread n)) (i : ℕ), i < 3 → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) →
    ∀ f, ∃ k f', k + 3 ≤ 4 * w.length ∧ J f' ∧
      Run ⟨atLevel i (links R L c w) ++ F, none, f⟩ p k ⟨atLevel (i + 1) (links R' L' c w) ++ F, none, f'⟩
  /-- the class `α` with an open left end -/
  left : ∀ (K : List (Fin n)) (j : ℕ) (F : List (Thread n)) (i : ℕ), Odd K.length → (∀ x ∈ K, x ≠ u ∧ ¬ Touched p x) →
    i < 3 → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) → ∀ f, ∃ k f', k + 3 ≤ 4 * w.length ∧ J f' ∧
      Run ⟨⟨j, K ++ headOf L w⟩ :: (atLevel i (links R L α w) ++ F), none, f⟩ p k
        ⟨⟨j, K ++ u :: headOf L' w⟩ :: (atLevel (i + 1) (links R' L' α w) ++ F), some u, f'⟩
  /-- the class `β` with an open right end -/
  right : ∀ (K : List (Fin n)) (j : ℕ) (F : List (Thread n)) (i : ℕ), (∀ x ∈ K, x ≠ u ∧ ¬ Touched p x) →
    i < 3 → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) → ∀ f, ∃ k f', k + 3 ≤ 4 * w.length ∧ J f' ∧
      Run ⟨⟨j, lastOf R w ++ K⟩ :: (atLevel i (links R L β w) ++ F), none, f⟩ p k
        ⟨⟨j, lastOf R' w ++ u :: K⟩ :: (atLevel (i + 1) (links R' L' β w) ++ F), some u, f'⟩

namespace TourRun

variable {R L R' L' : ι → List (Fin n)} {p p₁ p₂ : List (Edge n)} {u v b : Fin n} {w w₁ w₂ : List (Fin 3 × ι)}
  {α β δ : Fin 3} {J J₁ J₂ : Option (Edge n) → Prop} {g : Edge n} {y : ι}

theorem mono (h : TourRun R L R' L' p u w α β J₁) (hJ : ∀ f, J₁ f → J₂ f) : TourRun R L R' L' p u w α β J₂ where
  closed c F i hi hF f := by
    obtain ⟨k, f', h1, h2, h3⟩ := h.closed c F i hi hF f
    exact ⟨k, f', h1, hJ _ h2, h3⟩
  left K j F i hK hK' hi hF f := by
    obtain ⟨k, f', h1, h2, h3⟩ := h.left K j F i hK hK' hi hF f
    exact ⟨k, f', h1, hJ _ h2, h3⟩
  right K j F i hK hi hF f := by
    obtain ⟨k, f', h1, h2, h3⟩ := h.right K j F i hK hi hF f
    exact ⟨k, f', h1, hJ _ h2, h3⟩

/-- No gate, and one station, where a thread comes in at `u`. -/
theorem single_entry (hL : L y = u :: L' y) (hR : R y = R' y ++ [u]) :
    TourRun R L R' L' [] u [(α, y)] α β fun _ => True where
  closed c F i _ _ f := ⟨0, f, by simp, trivial, Run.refl _⟩
  left K j F i _ _ _ _ f := by
    refine ⟨0, f, by simp, trivial, ?_⟩
    have h : headOf L [(α, y)] = u :: headOf L' [(α, y)] := hL
    rw [h]
    exact (Run.refl _).pick_end (by simp [threadSites_cons])
  right K j F i _ _ _ f := by
    refine ⟨0, f, by simp, trivial, ?_⟩
    have h : lastOf R [(α, y)] ++ K = lastOf R' [(α, y)] ++ u :: K := by
      change R y ++ K = R' y ++ u :: K
      rw [hR, List.append_assoc, List.singleton_append]
    rw [h]
    exact (Run.refl _).pick_end (by simp [threadSites_cons])

/-- **Two readings and a gate that joins them.** The gates `p₁` are read first, the gates `p₂` next, and `g = {u, v}`
last. The thread between the two tours meets at `g`. -/
theorem append (h₁ : TourRun R L R' L' p₁ u w₁ α δ J₁) (h₂ : TourRun R L R' L' p₂ v w₂ δ β J₂) (hg : IsGate g u v)
    (hαδ : α ≠ δ) (hδβ : δ ≠ β) (hw₁ : w₁ ≠ []) (hδ : (w₂.map Prod.fst).head? = some δ) (hu : ¬ Touched p₂ u)
    (ho₁ : ∀ s ∈ w₁, ∀ x, x ∈ L' s.2 ∨ x ∈ R' s.2 → x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x)
    (he₁ : ∀ s ∈ w₁, Even (R' s.2).length)
    (hi₂ : ∀ s ∈ w₂, ∀ x, x ∈ L s.2 ∨ x ∈ R s.2 → x ≠ u ∧ ¬ Touched p₁ x)
    (ho₂ : ∀ s ∈ w₂, ∀ x, x ∈ L' s.2 ∨ x ∈ R' s.2 → x ≠ u ∧ x ≠ v) :
    TourRun R L R' L' (g :: (p₂ ++ p₁)) u (w₁ ++ w₂) α β fun f => f = some g := by
  have hw₂ : w₂ ≠ [] := by
    rintro rfl
    simp at hδ
  have huv : u ≠ v := hg.ne
  have ht : ∀ x, (x ≠ u ∧ ¬ Touched (g :: (p₂ ++ p₁)) x) ↔ x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x ∧ ¬ Touched p₁ x := by
    intro x
    rw [touched_join hg]
    tauto
  have a1 := headOf_sites ho₁
  have a2 := lastOf_sites ho₁
  have a3 := links_sites ho₁
  have b1 := headOf_sites hi₂
  have b2 := lastOf_sites hi₂
  have b3 := links_sites hi₂
  have c1 := headOf_sites ho₂
  have c2 := lastOf_sites ho₂
  have c3 := links_sites ho₂
  have hlen : (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
  have hev : Even (lastOf R' w₁).length := lastOf_of_forall (P := fun t => Even t.length) (by simp) he₁
  refine ⟨?_, ?_, ?_⟩
  · intro c F i hi hF f
    simp only [ht] at hF
    by_cases hc : δ = c
    · subst hc
      obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.right (headOf L w₂) i (atLevel i (links R L δ w₂) ++ F) i b1 hi
        (by by_parts) f
      obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.left (lastOf R' w₁ ++ [u]) i (atLevel (i + 1) (links R' L' δ w₁) ++ F) i
        (by simpa using hev.add_one) (by
          intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          grind) hi (by by_parts) none
      simp only [List.append_assoc, List.singleton_append] at r₂
      have r₃ := (r₁.rest_end.trans (r₂.perm_start (by perm_lists))).rest_end.meet_end hg hev hi
      refine ⟨_, _, ?_, rfl, (r₃.perm_end ?_).perm_start ?_⟩
      · omega
      · rw [links_append_self hw₁ hδ]
        perm_lists
      · rw [links_append_self hw₁ hδ]
        perm_lists
    · obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.closed c (atLevel i (links R L c w₂) ++ F) i hi (by by_parts) f
      obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.closed c (atLevel (i + 1) (links R' L' c w₁) ++ F) i hi (by by_parts) f₁
      have r₃ := (r₁.trans (r₂.perm_start (by perm_lists))).gate_end hg
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim)
        (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
      refine ⟨_, _, ?_, rfl, (r₃.perm_end ?_).perm_start ?_⟩
      · omega
      · rw [links_append_of_ne hw₁ hδ hc]
        perm_lists
      · rw [links_append_of_ne hw₁ hδ hc]
        perm_lists
  · intro K j F i hK hK' hi hF f
    simp only [ht] at hF hK'
    rw [headOf_append hw₁, headOf_append hw₁, links_append_of_ne hw₁ hδ hαδ.symm, links_append_of_ne hw₁ hδ hαδ.symm]
    obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.left K j (atLevel i (links R L α w₂) ++ F) i hK (by grind) hi (by by_parts) f
    obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.closed α
      (⟨j, K ++ u :: headOf L' w₁⟩ :: (atLevel (i + 1) (links R' L' α w₁) ++ F)) i hi (by by_parts) none
    have r₃ := ((r₁.rest_end.trans (r₂.perm_start (by perm_lists))).pick_end (x := u)
      (by simp [threadSites_append, threadSites_cons])).gate_end hg (fun _ => rfl)
        (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
    refine ⟨_, _, ?_, rfl, (r₃.perm_end ?_).perm_start ?_⟩
    · omega
    · perm_lists
    · perm_lists
  · intro K j F i hK hi hF f
    simp only [ht] at hF hK
    rw [lastOf_append hw₂, lastOf_append hw₂, links_append_of_ne hw₁ hδ hδβ, links_append_of_ne hw₁ hδ hδβ]
    obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.closed β (⟨j, lastOf R w₂ ++ K⟩ :: (atLevel i (links R L β w₂) ++ F)) i hi
      (by by_parts) f
    obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.right K j (atLevel (i + 1) (links R' L' β w₁) ++ F) i (by grind) hi
      (by by_parts) f₁
    have r₃ := ((r₁.trans (r₂.perm_start (by perm_lists))).gate_end hg
      (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim) (fun _ => rfl)).slide_end hg.symm
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl)
    refine ⟨_, _, ?_, rfl, (r₃.perm_end ?_).perm_start ?_⟩
    · omega
    · perm_lists
    · perm_lists

/-- The second reading has no station. -/
theorem before (h₁ : TourRun R L R' L' p₁ u w α β J₁) (hg : IsGate g u v)
    (ho₁ : ∀ s ∈ w, ∀ x, x ∈ L' s.2 ∨ x ∈ R' s.2 → x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x) :
    TourRun R L R' L' (g :: (p₂ ++ p₁)) u w α β fun f => f = some g := by
  have huv : u ≠ v := hg.ne
  have ht : ∀ x, (x ≠ u ∧ ¬ Touched (g :: (p₂ ++ p₁)) x) ↔ x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x ∧ ¬ Touched p₁ x := by
    intro x
    rw [touched_join hg]
    tauto
  have a1 := headOf_sites ho₁
  have a2 := lastOf_sites ho₁
  have a3 := links_sites ho₁
  refine ⟨?_, ?_, ?_⟩
  · intro c F i hi hF f
    simp only [ht] at hF
    obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.closed c F i hi (by by_parts) f
    obtain ⟨f₂, r₂⟩ := Run.pass_all (W := p₂) (T := atLevel (i + 1) (links R' L' c w) ++ F) (by by_parts) none f₁
    have r₃ := (r₁.trans r₂).gate_end hg
      (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
    exact ⟨_, _, by omega, rfl, r₃⟩
  · intro K j F i hK hK' hi hF f
    simp only [ht] at hF hK'
    obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.left K j F i hK (by grind) hi (by by_parts) f
    obtain ⟨f₂, r₂⟩ := Run.pass_moving (W := p₂) (m := some u)
      (T := ⟨j, K ++ u :: headOf L' w⟩ :: (atLevel (i + 1) (links R' L' α w) ++ F))
      (show ∀ x ∈ _, Touched p₂ x → some u = some x by by_parts) f₁
    have r₃ := (r₁.trans r₂).gate_end hg (fun _ => rfl)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
    exact ⟨_, _, by omega, rfl, r₃⟩
  · intro K j F i hK hi hF f
    simp only [ht] at hF hK
    obtain ⟨k₁, f₁, hk₁, -, r₁⟩ := h₁.right K j F i (by grind) hi (by by_parts) f
    obtain ⟨f₂, r₂⟩ := Run.pass_moving (W := p₂) (m := some u)
      (T := ⟨j, lastOf R' w ++ u :: K⟩ :: (atLevel (i + 1) (links R' L' β w) ++ F))
      (show ∀ x ∈ _, Touched p₂ x → some u = some x by by_parts) f₁
    have r₃ := (r₁.trans r₂).gate_end hg (fun _ => rfl)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
    exact ⟨_, _, by omega, rfl, r₃⟩

/-- The first reading has no station. The moving site changes from `v` to `u` at the last gate. -/
theorem after (h₂ : TourRun R L R' L' p₂ v w α β J₂) (hg : IsGate g u v)
    (hi₂ : ∀ s ∈ w, ∀ x, x ∈ L s.2 ∨ x ∈ R s.2 → x ≠ u ∧ ¬ Touched p₁ x)
    (ho₂ : ∀ s ∈ w, ∀ x, x ∈ L' s.2 ∨ x ∈ R' s.2 → x ≠ u ∧ x ≠ v) :
    TourRun R L R' L' (g :: (p₂ ++ p₁)) u w α β fun f => f = some g := by
  have huv : u ≠ v := hg.ne
  have ht : ∀ x, (x ≠ u ∧ ¬ Touched (g :: (p₂ ++ p₁)) x) ↔ x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x ∧ ¬ Touched p₁ x := by
    intro x
    rw [touched_join hg]
    tauto
  have b1 := headOf_sites hi₂
  have b2 := lastOf_sites hi₂
  have b3 := links_sites hi₂
  have c1 := headOf_sites ho₂
  have c2 := lastOf_sites ho₂
  have c3 := links_sites ho₂
  refine ⟨?_, ?_, ?_⟩
  · intro c F i hi hF f
    simp only [ht] at hF
    obtain ⟨f₁, r₁⟩ := Run.pass_all (W := p₁) (T := atLevel i (links R L c w) ++ F) (by by_parts) none f
    obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.closed c F i hi (by by_parts) f₁
    have r₃ := (r₁.trans r₂).gate_end hg
      (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
    exact ⟨_, _, by omega, rfl, r₃⟩
  · intro K j F i hK hK' hi hF f
    simp only [ht] at hF hK'
    obtain ⟨f₁, r₁⟩ := Run.pass_all (W := p₁) (T := ⟨j, K ++ headOf L w⟩ :: (atLevel i (links R L α w) ++ F))
      (by by_parts) none f
    obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.left K j F i hK (by grind) hi (by by_parts) f₁
    have r₃ := ((r₁.trans r₂).gate_end hg
      (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim) (fun _ => rfl)).slide_end hg.symm
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl)
    exact ⟨_, _, by omega, rfl, r₃⟩
  · intro K j F i hK hi hF f
    simp only [ht] at hF hK
    obtain ⟨f₁, r₁⟩ := Run.pass_all (W := p₁) (T := ⟨j, lastOf R w ++ K⟩ :: (atLevel i (links R L β w) ++ F))
      (by by_parts) none f
    obtain ⟨k₂, f₂, hk₂, -, r₂⟩ := h₂.right K j F i (by grind) hi (by by_parts) f₁
    have r₃ := ((r₁.trans r₂).gate_end hg
      (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim) (fun _ => rfl)).slide_end hg.symm
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl)
    exact ⟨_, _, by omega, rfl, r₃⟩

/-- **A thread goes out at `v`,** which is on the last gate `g = {u, v}`. The new station `y` is at the end of the tour;
its end is the site `b`, which rests. -/
theorem exit (h : TourRun R L R' L' p u w α δ fun f => f = some g) (hg : IsGate g u v) (hαδ : α ≠ δ) (hδβ : δ ≠ β)
    (hw : w ≠ []) (hv : Touched p v) (ho : ∀ s ∈ w, ∀ x, x ∈ L' s.2 ∨ x ∈ R' s.2 → x ≠ u ∧ x ≠ v)
    (hb : b ≠ u ∧ ¬ Touched p b) (hL : L y = [b]) (hR : R y = [b]) (hL' : L' y = [v, b]) (hR' : R' y = [b, v]) :
    TourRun R L R' L' p u (w ++ [(δ, y)]) α β fun _ => True := by
  have huv : u ≠ v := hg.ne
  have hv' : ∀ x, ¬ Touched p x → x ≠ v := by
    rintro x hx rfl
    exact hx hv
  have hbv := hv' b hb.2
  have c1 := headOf_sites ho
  have c2 := lastOf_sites ho
  have c3 := links_sites ho
  have hδ : (([(δ, y)] : List (Fin 3 × ι)).map Prod.fst).head? = some δ := rfl
  have hlen : (w ++ [(δ, y)]).length = w.length + 1 := by simp
  have e1 : headOf L [(δ, y)] = [b] := hL
  have e2 : headOf L' [(δ, y)] = [v, b] := hL'
  have e3 : lastOf R [(δ, y)] = [b] := hR
  have e4 : lastOf R' [(δ, y)] = [b, v] := hR'
  have e5 : ∀ c, links R L c [(δ, y)] = [] := fun _ => rfl
  have e6 : ∀ c, links R' L' c [(δ, y)] = [] := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro c F i hi hF f
    by_cases hc : δ = c
    · subst hc
      rw [links_append_self hw hδ, links_append_self hw hδ, e1, e2, e5, e6]
      obtain ⟨k, f', hk, rfl, r₁⟩ := h.right [b] i F i (by simpa using hb) hi hF f
      have r₂ := ((r₁.slide_end hg (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl)).rest_end).lift_end hi
      refine ⟨_, _, ?_, trivial, (r₂.perm_end ?_).perm_start ?_⟩
      · omega
      · perm_lists
      · perm_lists
    · rw [links_append_of_ne hw hδ hc, links_append_of_ne hw hδ hc, e5, e6, List.append_nil, List.append_nil]
      obtain ⟨k, f', hk, -, r₁⟩ := h.closed c F i hi hF f
      exact ⟨k, f', by omega, trivial, r₁⟩
  · intro K j F i hK hK' hi hF f
    rw [headOf_append hw, headOf_append hw, links_append_of_ne hw hδ hαδ.symm, links_append_of_ne hw hδ hαδ.symm,
      e5, e6, List.append_nil, List.append_nil]
    obtain ⟨k, f', hk, -, r₁⟩ := h.left K j F i hK hK' hi hF f
    exact ⟨k, f', by omega, trivial, r₁⟩
  · intro K j F i hK hi hF f
    rw [lastOf_append (by simp), lastOf_append (by simp), links_append_of_ne hw hδ hδβ, links_append_of_ne hw hδ hδβ,
      e3, e4, e5, e6, List.append_nil, List.append_nil]
    obtain ⟨k, f', hk, rfl, r₁⟩ := h.closed β (⟨j, [b] ++ K⟩ :: F) i hi (by by_parts) f
    have r₂ := ((r₁.perm_end (T' := ⟨j, [b] ++ K⟩ :: (atLevel (i + 1) (links R' L' β w) ++ F))
      (by perm_lists)).turn_end hg.symm (by simp) (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl)
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl)).pick_end (x := u) (by simp [threadSites_cons])
    refine ⟨_, _, ?_, trivial, r₂.perm_start ?_⟩
    · omega
    · perm_lists

/-- A thread goes out at `v`, and there is no other station. Both open ends turn at the last gate. -/
theorem single_exit (hg : IsGate g u v) (hb : b ≠ u ∧ ¬ Touched (g :: p) b) (hL : L y = [b]) (hR : R y = [b])
    (hL' : L' y = [v, b]) (hR' : R' y = [b, v]) :
    TourRun R L R' L' (g :: p) u [(α, y)] α β fun _ => True := by
  have huv : u ≠ v := hg.ne
  have ht : ∀ x, (x ≠ u ∧ ¬ Touched (g :: p) x) ↔ x ≠ u ∧ x ≠ v ∧ ¬ Touched p x := by
    intro x
    rw [touched_cons, hg.onGate_iff]
    tauto
  rw [ht] at hb
  have e1 : headOf L [(α, y)] = [b] := hL
  have e2 : headOf L' [(α, y)] = [v, b] := hL'
  have e3 : lastOf R [(α, y)] = [b] := hR
  have e4 : lastOf R' [(α, y)] = [b, v] := hR'
  have e5 : ∀ c i, atLevel i (links R L c [(α, y)]) = [] := fun _ _ => rfl
  have e6 : ∀ c i, atLevel i (links R' L' c [(α, y)]) = [] := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro c F i hi hF f
    simp only [ht] at hF
    rw [e5, e6]
    obtain ⟨f₁, r₁⟩ := Run.pass_all (W := p) (T := [] ++ F) (by by_parts) none f
    have r₃ := r₁.gate_end hg (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)
    exact ⟨_, _, by simp, trivial, r₃⟩
  · intro K j F i hK hK' hi hF f
    simp only [ht] at hF hK'
    rw [e1, e2, e5, e6]
    obtain ⟨f₁, r₁⟩ := Run.pass_all (W := p) (T := ⟨j, K ++ [b]⟩ :: ([] ++ F)) (by by_parts) none f
    have r₃ := ((r₁.gate_end hg (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)).turn_end hg hK
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl)
        (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl)).pick_end (x := u) (by simp [threadSites_cons])
    exact ⟨_, _, by simp, trivial, r₃⟩
  · intro K j F i hK hi hF f
    simp only [ht] at hF hK
    rw [e3, e4, e5, e6]
    obtain ⟨f₁, r₁⟩ := Run.pass_all (W := p) (T := ⟨j, [b] ++ K⟩ :: ([] ++ F)) (by by_parts) none f
    have r₃ := ((r₁.gate_end hg (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl |>.elim)
      (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl |>.elim)).turn_end hg.symm (by simp)
        (fun h => (show ∀ x ∈ _, x ≠ v by by_parts) v h rfl)
        (fun h => (show ∀ x ∈ _, x ≠ u by by_parts) u h rfl)).pick_end (x := u) (by simp [threadSites_cons])
    exact ⟨_, _, by simp, trivial, r₃⟩

end TourRun

end StrongKDesign

end
