import Designs.Weak.Relative.HigherMoments.EveryCircuit.Waiting

/-!
# The links between neighbours in a tour

`exists_stage` gives a tour through sites where threads come in (*entries*) and sites where threads go out (*exits*),
with a class for each pair of neighbours. This file turns the tour into links. An entry `a` stands for the site `a`,
an exit `z` for its partner `b z`. No operator occurs.

## Main definitions and results

* `used c w`: the stations of the tour `w` that are on a thread of the class `c`. `used_sublist`: each of them once.
* `exists_tour_classes`: the two classes at each station as functions.
* `tourSite`, `threadSites_tourIn`: the site of a station, and the sites of the threads before the reading.
* **`exists_tour_links`**: the links between neighbours.
* **`tour_after`**: after the reading, the threads are finished or wait at the exits.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## The stations of one class -/

section Classes

variable {κ ι : Type*} [DecidableEq κ]

/-- The stations of a tour that are on a thread of the class `c`. -/
def used (c : κ) : List (κ × ι) → List ι
  | [] => []
  | [_] => []
  | i :: j :: w => (if j.1 = c then [i.2, j.2] else []) ++ used c (j :: w)

/-- Neighbouring pairs of a tour have different classes, so a station is on one thread of each class at most. -/
theorem used_sublist (c : κ) : ∀ w : List (κ × ι), (w.map Prod.fst).IsChain (· ≠ ·) →
    (used c w).Sublist (w.map Prod.snd) ∧ ∀ i w', w = i :: w' → i.1 = c → (used c w).Sublist (w'.map Prod.snd)
  | [], _ => ⟨.slnil, fun _ _ h => by simp at h⟩
  | [_], _ => ⟨List.nil_sublist _, fun _ _ _ _ => List.nil_sublist _⟩
  | i :: j :: w, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    obtain ⟨h3, h4⟩ := used_sublist c (j :: w) h2
    by_cases hj : j.1 = c
    · have h5 : used c (i :: j :: w) = i.2 :: j.2 :: used c (j :: w) := by simp [used, hj]
      refine ⟨?_, ?_⟩
      · rw [h5]
        exact ((h4 j w rfl hj).cons_cons _).cons_cons _
      · intro i' w' hw hi
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw
        exact (h1 (hi.trans hj.symm)).elim
    · have h5 : used c (i :: j :: w) = used c (j :: w) := by simp [used, hj]
      rw [h5]
      refine ⟨h3.cons _, ?_⟩
      intro i' w' hw _
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      exact h3

theorem used_eq_nil {c : κ} : ∀ {w : List (κ × ι)}, (∀ i ∈ w, i.1 ≠ c) → used c w = []
  | [], _ => rfl
  | [_], _ => rfl
  | i :: j :: w, h => by
    have h1 := used_eq_nil (w := j :: w) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [used, h1, h j (by simp)]

/-- **The two classes at each station of a tour** as functions `lc` and `rc`. -/
theorem exists_tour_classes [DecidableEq ι] (β : κ) {κ₀ κ₁ : κ} (h₀ : κ₀ ≠ κ₁) : ∀ w : List (κ × ι),
    (w.map Prod.snd).Nodup → (w.map Prod.fst ++ [β]).IsChain (· ≠ ·) → ∃ lc rc : ι → κ, (∀ s, lc s ≠ rc s) ∧
      (∀ i ∈ w, lc i.2 = i.1) ∧ ∀ c, ∀ s ∈ used c w, c = lc s ∨ c = rc s
  | [], _, _ => ⟨fun _ => κ₀, fun _ => κ₁, fun _ => h₀, fun _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim⟩
  | [i], _, h => by
    refine ⟨Function.update (fun _ => κ₀) i.2 i.1, Function.update (fun _ => κ₁) i.2 β, fun s => ?_, fun j hj => ?_,
      fun _ _ h => (List.not_mem_nil h).elim⟩
    · rcases eq_or_ne s i.2 with rfl | hs
      · simpa using h
      · simpa [Function.update_of_ne hs] using h₀
    · obtain rfl := List.mem_singleton.1 hj
      simp
  | i :: j :: w, hn, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.1 hn
    obtain ⟨lc, rc, h3, h4, h5⟩ := exists_tour_classes β h₀ (j :: w) hn2 h2
    have hne : ∀ s ∈ (j :: w).map Prod.snd, s ≠ i.2 := fun s hs hs' => hn1 (hs' ▸ hs)
    refine ⟨Function.update lc i.2 i.1, Function.update rc i.2 j.1, fun s => ?_, fun x hx => ?_, fun c s hs => ?_⟩
    · rcases eq_or_ne s i.2 with rfl | hs
      · simpa using h1
      · simpa [Function.update_of_ne hs] using h3 s
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · rw [Function.update_of_ne (hne _ (List.mem_map_of_mem hx))]
        exact h4 x hx
    · rcases List.mem_append.1 hs with hs | hs
      · split_ifs at hs with hj
        · rcases List.mem_cons.1 hs with rfl | hs
          · right
            simp [hj]
          · obtain rfl := List.mem_singleton.1 hs
            left
            rw [Function.update_of_ne (hne _ (List.mem_map_of_mem List.mem_cons_self)), h4 j List.mem_cons_self, hj]
        · exact (List.not_mem_nil hs).elim
      · have h6 : s ∈ (j :: w).map Prod.snd :=
          (used_sublist c (j :: w) (List.IsChain.left_of_append h2)).1.subset hs
        rw [Function.update_of_ne (hne s h6), Function.update_of_ne (hne s h6)]
        exact h5 c s hs

end Classes

/-! ## Threads and new names of the classes -/

section Names

variable {κ κ' ι : Type*} [DecidableEq κ] [DecidableEq κ'] (st : ι → Station n)

theorem tourIn_eq_nil {c : κ} : ∀ {w : List (κ × ι)}, (∀ i ∈ w, i.1 ≠ c) → tourIn st c w = []
  | [], _ => rfl
  | [_], _ => rfl
  | i :: j :: w, h => by
    have h1 := tourIn_eq_nil (w := j :: w) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [tourIn, h1, h j (by simp)]

theorem tourIn_map {g : κ → κ'} (hg : Function.Injective g) (c : κ) : ∀ w : List (κ × ι),
    tourIn st (g c) (w.map (Prod.map g id)) = tourIn st c w
  | [] => rfl
  | [_] => rfl
  | i :: j :: w => by
    have h1 := tourIn_map hg c (j :: w)
    simp only [List.map_cons] at h1 ⊢
    simp only [tourIn, h1, Prod.map_fst, Prod.map_snd, id_eq, hg.eq_iff]

theorem used_map {g : κ → κ'} (hg : Function.Injective g) (c : κ) : ∀ w : List (κ × ι),
    used (g c) (w.map (Prod.map g id)) = used c w
  | [] => rfl
  | [_] => rfl
  | i :: j :: w => by
    have h1 := used_map hg c (j :: w)
    simp only [List.map_cons] at h1 ⊢
    simp only [used, h1, Prod.map_fst, Prod.map_snd, id_eq, hg.eq_iff]

theorem tourOut_map {g : κ → κ'} (hg : Function.Injective g) (c : κ) : ∀ w : List (κ × ι),
    tourOut st (g c) (w.map (Prod.map g id)) = tourOut st c w
  | [] => rfl
  | [_] => rfl
  | i :: j :: w => by
    have h1 := tourOut_map hg c (j :: w)
    simp only [List.map_cons] at h1 ⊢
    simp only [tourOut, h1, Prod.map_fst, Prod.map_snd, id_eq, hg.eq_iff]

end Names

/-! ## Links and threads of a tour -/

/-- The stations of a tour to which nothing is attached. -/
def bareStation (b : Fin n → Fin n) : Fin n ⊕ Fin n → Station n := station (fun _ => []) (fun _ => []) b

/-- The site for which a station stands: an entry for itself, an exit for its partner. -/
def tourSite (b : Fin n → Fin n) : Fin n ⊕ Fin n → Fin n := Sum.elim id b

theorem bareStation_rightIn (b : Fin n → Fin n) (s : Fin n ⊕ Fin n) : (bareStation b s).rightIn = [tourSite b s] := by
  rcases s with a | z <;> rfl

theorem bareStation_leftIn (b : Fin n → Fin n) (s : Fin n ⊕ Fin n) : (bareStation b s).leftIn = [tourSite b s] := by
  rcases s with a | z <;> rfl

/-- The entries in a list of stations. -/
def entries (U : List (Fin n ⊕ Fin n)) : List (Fin n) := U.filterMap Sum.getLeft?

/-- The exits in a list of stations. -/
def exits (U : List (Fin n ⊕ Fin n)) : List (Fin n) := U.filterMap Sum.getRight?

theorem mem_entries {U : List (Fin n ⊕ Fin n)} {a : Fin n} : a ∈ entries U ↔ Sum.inl a ∈ U := by
  simp [entries, List.mem_filterMap]

theorem mem_exits {U : List (Fin n ⊕ Fin n)} {z : Fin n} : z ∈ exits U ↔ Sum.inr z ∈ U := by
  simp [exits, List.mem_filterMap]

/-- The sites of the stations are the entries and the partners of the exits. -/
theorem tourSite_perm (b : Fin n → Fin n) : ∀ U : List (Fin n ⊕ Fin n),
    (U.map (tourSite b)).Perm (entries U ++ (exits U).map b)
  | [] => .refl _
  | .inl a :: U => (tourSite_perm b U).cons a
  | .inr z :: U => ((tourSite_perm b U).cons (b z)).trans List.perm_middle.symm

theorem entries_nodup {U : List (Fin n ⊕ Fin n)} (h : U.Nodup) : (entries U).Nodup := by
  refine h.filterMap ?_
  rintro (a | z) (a' | z') y h1 h2 <;> simp_all

theorem exits_nodup {U : List (Fin n ⊕ Fin n)} (h : U.Nodup) : (exits U).Nodup := by
  refine h.filterMap ?_
  rintro (a | z) (a' | z') y h1 h2 <;> simp_all

section Links

variable {κ : Type*} [DecidableEq κ] {P : List (Finset (Fin n))} {b : Fin n → Fin n}

/-- The sites of the threads of a class before the reading. -/
theorem threadSites_tourIn (l : ℕ) (c : κ) : ∀ w : List (κ × (Fin n ⊕ Fin n)),
    threadSites (atLevel l (tourIn (bareStation b) c w)) = (used c w).map (tourSite b)
  | [] => rfl
  | [_] => rfl
  | i :: j :: w => by
    have h1 := threadSites_tourIn l c (j :: w)
    by_cases hj : j.1 = c
    · simp only [tourIn, used, hj, ite_true, bareStation_rightIn, bareStation_leftIn, atLevel, List.map_append,
        threadSites_append, List.map_cons, List.map_nil] at h1 ⊢
      rw [h1]
      rfl
    · simp only [tourIn, used, hj, ite_false, List.nil_append]
      exact h1

/-- **The links between neighbours in a tour.** -/
theorem exists_tour_links : ∀ w : List (κ × (Fin n ⊕ Fin n)), (∀ c, ((used c w).map (tourSite b)).Nodup) →
    ∃ L : κ → List (Edge n), (∀ c, linkEnds (L c) = (used c w).map (tourSite b)) ∧
      (∀ c, List.Forall₂ (StartsAs P) (L c) (atLevel 0 (tourIn (bareStation b) c w))) ∧
        w.IsChain fun i j => ∃ l ∈ L j.1, IsGate l (tourSite b i.2) (tourSite b j.2)
  | [], _ => ⟨fun _ => [], fun _ => rfl, fun _ => .nil, .nil⟩
  | [i], _ => ⟨fun _ => [], fun _ => rfl, fun _ => .nil, List.isChain_singleton _⟩
  | i :: j :: w, h => by
    have h0 : ∀ c, ((used c (j :: w)).map (tourSite b)).Nodup := fun c =>
      (h c).sublist ((List.sublist_append_right _ _).map _)
    obtain ⟨L, h1, h2, h3⟩ := exists_tour_links (j :: w) h0
    have hne : tourSite b i.2 ≠ tourSite b j.2 := by
      have h4 := h j.1
      simp only [used, ite_true, List.map_append, List.map_cons, List.map_nil] at h4
      have h5 := (List.nodup_append.1 h4).1
      simpa using h5
    refine ⟨fun c => (if j.1 = c then [⟨(tourSite b i.2, tourSite b j.2), hne⟩] else []) ++ L c, fun c => ?_,
      fun c => ?_, List.isChain_cons_cons.2 ⟨⟨⟨(tourSite b i.2, tourSite b j.2), hne⟩,
        List.mem_append_left _ (by simp), Or.inl ⟨rfl, rfl⟩⟩, h3.imp ?_⟩⟩
    · rw [linkEnds_append, h1 c]
      by_cases hj : j.1 = c <;> simp [used, hj, linkEnds]
    · by_cases hj : j.1 = c
      · simp only [tourIn, hj, ite_true, bareStation_rightIn, bareStation_leftIn]
        exact .cons ⟨rfl, [], .nil, rfl⟩ (h2 c)
      · simp only [tourIn, hj, ite_false, List.nil_append]
        exact h2 c
    · rintro x y ⟨l, hl, hxy⟩
      exact ⟨l, List.mem_append_right _ hl, hxy⟩

/-- All stations of a tour are connected with the first one. -/
theorem tour_connected {Λ : Fin 5 → List (Edge n)} :
    ∀ (i : Fin 5 × (Fin n ⊕ Fin n)) (w : List (Fin 5 × (Fin n ⊕ Fin n))),
    ((i :: w).IsChain fun i j => ∃ l ∈ Λ j.1, IsGate l (tourSite b i.2) (tourSite b j.2)) → ∀ j ∈ i :: w,
      Relation.ReflTransGen (Linked P Λ) (tourSite b j.2) (tourSite b i.2)
  | i, [], _, j, hj => by
    obtain rfl := List.mem_singleton.1 hj
    exact .refl
  | i, i' :: w, h, j, hj => by
    obtain ⟨⟨l, hl, h1⟩, h2⟩ := List.isChain_cons_cons.1 h
    rcases List.mem_cons.1 hj with rfl | hj
    · exact .refl
    · exact (tour_connected i' w h2 j hj).tail (linked_symm _ _ (Or.inr ⟨_, l, hl, h1⟩))

/-- One thread after the reading. -/
theorem pair_after {pr : Fin n → Fin 5 × Fin 5} {c : Fin 5} (s s' : Fin n ⊕ Fin n)
    (h : ∀ z ∈ exits [s, s'], c = (pr z).1 ∨ c = (pr z).2) (F : List (Thread n)) (m : Option (Fin n))
    (f : Option (Edge n)) : ∃ Q, Waiting pr b c (exits [s, s']) Q ∧
      Run ⟨⟨1, (bareStation b s).rightOut ++ (bareStation b s').leftOut⟩ :: F, m, f⟩ [] 0 ⟨Q ++ F, m, f⟩ := by
  rcases s with a | z <;> rcases s' with a' | z'
  · exact ⟨[], .nil, Run.drop_head m f⟩
  · exact ⟨[⟨1, [z', b z']⟩], .one (by norm_num) (h z' (by simp [exits])) .nil, .refl _⟩
  · exact ⟨[⟨1, [z, b z]⟩], .one (by norm_num) (h z (by simp [exits])) .nil, Run.flip_head rfl m f⟩
  · exact ⟨[⟨1, [b z, z, z', b z']⟩], .two le_rfl (h z (by simp [exits])) (h z' (by simp [exits])) .nil, .refl _⟩

/-- **After the reading** the threads between entries are finished, and the others wait at the exits. -/
theorem tour_after {pr : Fin n → Fin 5 × Fin 5} {c : Fin 5} (m : Option (Fin n)) (f : Option (Edge n)) :
    ∀ (w : List (Fin 5 × (Fin n ⊕ Fin n))) (F : List (Thread n)),
      (∀ z ∈ exits (used c w), c = (pr z).1 ∨ c = (pr z).2) → ∃ Q, Waiting pr b c (exits (used c w)) Q ∧
        Run ⟨atLevel 1 (tourOut (bareStation b) c w) ++ F, m, f⟩ [] 0 ⟨Q ++ F, m, f⟩
  | [], F, _ => ⟨[], .nil, .refl _⟩
  | [_], F, _ => ⟨[], .nil, .refl _⟩
  | i :: j :: w, F, h => by
    by_cases hj : j.1 = c
    · have h1 : exits (used c (i :: j :: w)) = exits [i.2, j.2] ++ exits (used c (j :: w)) := by
        simp only [used, hj, ite_true, exits, List.filterMap_append]
      have h2 : atLevel 1 (tourOut (bareStation b) c (i :: j :: w)) ++ F =
          ⟨1, (bareStation b i.2).rightOut ++ (bareStation b j.2).leftOut⟩ ::
            (atLevel 1 (tourOut (bareStation b) c (j :: w)) ++ F) := by
        simp [tourOut, hj, atLevel]
      rw [h1] at h ⊢
      rw [h2]
      obtain ⟨Q₁, hQ₁, r₁⟩ := pair_after (pr := pr) (b := b) (c := c) i.2 j.2
        (fun z hz => h z (List.mem_append_left _ hz)) (atLevel 1 (tourOut (bareStation b) c (j :: w)) ++ F) m f
      obtain ⟨Q₂, hQ₂, r₂⟩ := tour_after m f (j :: w) (Q₁ ++ F) fun z hz => h z (List.mem_append_right _ hz)
      refine ⟨Q₁ ++ Q₂, hQ₁.append hQ₂, r₁.free_trans (.free_trans (.of_perm ?_ m f) (r₂.trans_free (.of_perm ?_ m f)))⟩
      · simp only [← List.append_assoc]
        exact List.perm_append_comm.append_right F
      · simp only [← List.append_assoc]
        exact List.perm_append_comm.append_right F
    · have h1 : used c (i :: j :: w) = used c (j :: w) := by simp [used, hj]
      have h2 : tourOut (bareStation b) c (i :: j :: w) = tourOut (bareStation b) c (j :: w) := by simp [tourOut, hj]
      rw [h1] at h ⊢
      rw [h2]
      exact tour_after m f (j :: w) F h

end Links

end StrongKDesign

end
