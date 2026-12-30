import Designs.Weak.Relative.HigherMoments.EveryCircuit.OpenTours

/-!
# The order of reading: one site at a time

Let `W` be a list of gates and `u` a site. The gates of `W` that can influence the site `u` after `W` are read first,
the others later. Among the former some sites `A` carry threads into the reading, and other threads leave the reading
at some sites `Z`. This file finds an order of reading and a sequence of all sites in `A` and `Z`, a *tour*, such that
all neighbours in the tour can be joined with a bounded number of events for each site. Neighbours are divided into
three classes, and the threads of one class are joined together.

## Main definitions and results

* `Station`, `tourIn`, `tourOut`: the threads between the neighbours of a tour, before and after the reading.
* `OpenStage`: the statement for the induction, with open ends (`TourRun` in `OpenTours`). `OpenStage.join`,
  `OpenStage.exit`: the steps of the induction.
* **`exists_stage`**: the order, the tour and the runs.

**Order.** Let `W = g :: U`, so that `g` fires first and is read last. If `u` is not on `g`, read as for `U`; the gate
`g` is not used. If `g = {u, v}`, read for `U` and `u`, then for the rest of `U` and `v`, then `g`. This is a
depth-first search. The rest never contains a gate on `u`, so it can be exchanged with what is read
(`Reorder.append_comm`).

**Tour and classes**, by induction along the same recursion (on the length of the list, for all `u`). The statement for
the induction has two open ends: in addition a thread `K ++ (leftIn of the first station)` of the class `α`, and a
thread `(rightIn of the last station) ++ K'` of the class `β`. They become `K ++ [u] ++ leftOut` and `rightOut ++ [u]
++ K'`, with `u` as the moving site and with `joined` equal to the last gate. Each of the two can also be absent. Let
`g = {u, v}`, let `J₁` be the stations that belong to the first reading, `J₂` those of the second (a site in `A`
belongs to the first reading that touches it, a site in `Z` to the last), and let `v` be possibly in `Z` itself.

* `J₁`, `J₂` not empty: the tour is that of `J₁` with the classes `(α, δ)`, then that of `J₂` with `(δ, β)`, where `δ`
  is the third class. In the class `δ` both open ends come to rest at `u` and `v` and meet at `g`: three events. In the
  class `α` the moving site rests at `u` while the second reading is done.
* One of them empty: the other tour; the moving site slides from `v` to `u` if necessary. There is no event, because no
  other site has to move. This is why long lists cost nothing.
* `v ∈ Z`: the station `exit v` is put at the end of the tour after `g`. Its left neighbour, in the third class `ε`,
  slides to `v` and rests there; its open right end, in the class `β`, is a turn at `g`. If `J₁` and `J₂` are empty, it
  is the only station, and both open ends are turns at `g`.

The number of events is at most `4 |J| - 3` for each class.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## Tours -/

/-- A station of a tour: the pieces of threads that end there, for the link to the left neighbour and for that to the
right neighbour, before and after the reading. The thread of a link consists of the right piece of a station and the
left piece of the next one. -/
structure Station (n : ℕ) where
  /-- left piece before the reading -/
  leftIn : List (Fin n)
  /-- left piece after the reading -/
  leftOut : List (Fin n)
  /-- right piece before the reading -/
  rightIn : List (Fin n)
  /-- right piece after the reading -/
  rightOut : List (Fin n)

/-- A thread comes in at the site `a`. The rest of the thread is `l` for the link to the left and `r` for that to the
right; both have an even number of sites, and the reading does not change them. -/
def Station.entry (a : Fin n) (l r : List (Fin n)) : Station n := ⟨a :: l, l, r ++ [a], r⟩

/-- A thread goes out at the site `z`. Its end is the site `b`, which rests during the reading. After the last gate on
`z` the sites `z` and the other site of this gate are inserted next to `b`. -/
def Station.exit (z b : Fin n) : Station n := ⟨[b], [z, b], [b], [b, z]⟩

/-- The stations of a stage: `Sum.inl a` is an entry at `a`, and `Sum.inr z` an exit at `z`. -/
def station (l r : Fin n → List (Fin n)) (b : Fin n → Fin n) : Fin n ⊕ Fin n → Station n
  | .inl a => .entry a (l a) (r a)
  | .inr z => .exit z (b z)

/-- The threads of the class `c` between neighbours of the tour, before the reading. A tour is a list of stations, each
with the class of the link to its left neighbour. -/
def tourIn {κ ι : Type*} [DecidableEq κ] (st : ι → Station n) (c : κ) : List (κ × ι) → List (List (Fin n))
  | [] => []
  | [_] => []
  | i :: j :: w => (if j.1 = c then [(st i.2).rightIn ++ (st j.2).leftIn] else []) ++ tourIn st c (j :: w)

/-- The threads of the class `c` between neighbours of the tour, after the reading. -/
def tourOut {κ ι : Type*} [DecidableEq κ] (st : ι → Station n) (c : κ) : List (κ × ι) → List (List (Fin n))
  | [] => []
  | [_] => []
  | i :: j :: w => (if j.1 = c then [(st i.2).rightOut ++ (st j.2).leftOut] else []) ++ tourOut st c (j :: w)

theorem tourIn_eq_links {ι : Type*} (st : ι → Station n) (c : Fin 3) : ∀ w : List (Fin 3 × ι),
    tourIn st c w = links (fun i => (st i).rightIn) (fun i => (st i).leftIn) c w
  | [] => rfl
  | [_] => rfl
  | _ :: j :: w => congrArg (_ ++ ·) (tourIn_eq_links st c (j :: w))

theorem tourOut_eq_links {ι : Type*} (st : ι → Station n) (c : Fin 3) : ∀ w : List (Fin 3 × ι),
    tourOut st c w = links (fun i => (st i).rightOut) (fun i => (st i).leftOut) c w
  | [] => rfl
  | [_] => rfl
  | _ :: j :: w => congrArg (_ ++ ·) (tourOut_eq_links st c (j :: w))

/-! ## The statement for the induction -/

/-- For the gates `p` and the site `u` there is a tour through the entries `A` and the exits `Z` with prescribed classes
before the first and after the last station, such that the runs exist also with open ends. -/
def OpenStage (p : List (Edge n)) (u : Fin n) (A Z : List (Fin n)) (J : Option (Edge n) → Prop) : Prop :=
  ∀ α β : Fin 3, α ≠ β → ∃ w : List (Fin 3 × (Fin n ⊕ Fin n)),
    (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr) ∧ (w.map Prod.fst).head? = some α ∧
      (w.map Prod.fst ++ [β]).IsChain (· ≠ ·) ∧ ∀ (l r : Fin n → List (Fin n)) (b : Fin n → Fin n),
        (∀ a ∈ A, Even (l a).length ∧ Even (r a).length ∧ ∀ x ∈ l a ++ r a, x ≠ u ∧ ¬ Touched p x) →
          (∀ z ∈ Z, b z ≠ u ∧ ¬ Touched p (b z)) →
            TourRun (fun s => (station l r b s).rightIn) (fun s => (station l r b s).leftIn)
              (fun s => (station l r b s).rightOut) (fun s => (station l r b s).leftOut) p u w α β J

section Stations

variable {A Z : List (Fin n)} {w : List (Fin 3 × (Fin n ⊕ Fin n))} {l r : Fin n → List (Fin n)} {b : Fin n → Fin n}
  {Q : Fin n → Prop}

theorem station_cases (h : (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr)) {s : Fin 3 × (Fin n ⊕ Fin n)}
    (hs : s ∈ w) : (∃ a ∈ A, s.2 = .inl a) ∨ ∃ z ∈ Z, s.2 = .inr z := by
  have h1 := h.mem_iff.1 (List.mem_map_of_mem hs)
  rw [List.mem_append, List.mem_map, List.mem_map] at h1
  exact h1.imp (fun ⟨a, ha, h2⟩ => ⟨a, ha, h2.symm⟩) fun ⟨a, ha, h2⟩ => ⟨a, ha, h2.symm⟩

/-- The sites at the stations before the reading. -/
theorem station_in (h : (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr))
    (hA : ∀ a ∈ A, Q a ∧ ∀ x ∈ l a ++ r a, Q x) (hZ : ∀ z ∈ Z, Q (b z)) :
    ∀ s ∈ w, ∀ x, x ∈ (station l r b s.2).leftIn ∨ x ∈ (station l r b s.2).rightIn → Q x := by
  intro s hs x hx
  rcases station_cases h hs with ⟨a, ha, h1⟩ | ⟨z, hz, h1⟩ <;> rw [h1] at hx
  · have h2 := hA a ha
    simp only [station, Station.entry, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx h2
    grind
  · have h2 := hZ z hz
    simp only [station, Station.exit, List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
    exact hx ▸ h2

/-- The sites at the stations after the reading. -/
theorem station_out (h : (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr))
    (hA : ∀ a ∈ A, ∀ x ∈ l a ++ r a, Q x) (hZ : ∀ z ∈ Z, Q z ∧ Q (b z)) :
    ∀ s ∈ w, ∀ x, x ∈ (station l r b s.2).leftOut ∨ x ∈ (station l r b s.2).rightOut → Q x := by
  intro s hs x hx
  rcases station_cases h hs with ⟨a, ha, h1⟩ | ⟨z, hz, h1⟩ <;> rw [h1] at hx
  · exact hA a ha x (List.mem_append.2 hx)
  · have h2 := hZ z hz
    simp only [station, Station.exit, List.mem_cons, List.not_mem_nil, or_false] at hx
    grind

theorem station_even (h : (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr)) (hA : ∀ a ∈ A, Even (r a).length) :
    ∀ s ∈ w, Even (station l r b s.2).rightOut.length := by
  intro s hs
  rcases station_cases h hs with ⟨a, ha, h1⟩ | ⟨z, hz, h1⟩ <;> rw [h1]
  · exact hA a ha
  · exact even_two

end Stations

private theorem exists_third : ∀ α β : Fin 3, ∃ δ : Fin 3, α ≠ δ ∧ δ ≠ β := by decide

namespace OpenStage

variable {p p₁ p₂ : List (Edge n)} {u v : Fin n} {A A' A₁ A₂ Z Z' Z₁ Z₂ : List (Fin n)} {g : Edge n}
  {J J' : Option (Edge n) → Prop}

theorem mono (h : OpenStage p u A Z J) (hJ : ∀ f, J f → J' f) : OpenStage p u A Z J' := by
  intro α β hαβ
  obtain ⟨w, h1, h2, h3, h4⟩ := h α β hαβ
  exact ⟨w, h1, h2, h3, fun l r b hl hb => (h4 l r b hl hb).mono hJ⟩

theorem perm (h : OpenStage p u A Z J) (hA : A.Perm A') (hZ : Z.Perm Z') : OpenStage p u A' Z' J := by
  intro α β hαβ
  obtain ⟨w, h1, h2, h3, h4⟩ := h α β hαβ
  exact ⟨w, h1.trans ((hA.map _).append (hZ.map _)), h2, h3, fun l r b hl hb =>
    h4 l r b (fun a ha => hl a (hA.mem_iff.1 ha)) fun z hz => hb z (hZ.mem_iff.1 hz)⟩

/-- **Two readings and the gate that joins them.** Each of the two may have no station, but not both. -/
theorem join (hg : IsGate g u v) (h₁ : A₁ ++ Z₁ ≠ [] → OpenStage p₁ u A₁ Z₁ fun _ => True)
    (h₂ : A₂ ++ Z₂ ≠ [] → OpenStage p₂ v A₂ Z₂ fun _ => True) (hne : (A₁ ++ Z₁) ++ (A₂ ++ Z₂) ≠ [])
    (hu : ¬ Touched p₂ u) (hA₂ : ∀ a ∈ A₂, a ≠ u ∧ ¬ Touched p₁ a) (hZ₁ : ∀ z ∈ Z₁, z ≠ u ∧ z ≠ v ∧ ¬ Touched p₂ z)
    (hZ₂ : ∀ z ∈ Z₂, z ≠ u ∧ z ≠ v) :
    OpenStage (g :: (p₂ ++ p₁)) u (A₁ ++ A₂) (Z₁ ++ Z₂) fun f => f = some g := by
  intro α β hαβ
  have ht : ∀ x, (x ≠ u ∧ ¬ Touched (g :: (p₂ ++ p₁)) x) ↔ x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x ∧ ¬ Touched p₁ x := by
    intro x
    rw [touched_join hg]
    tauto
  simp only [ht]
  by_cases e₁ : A₁ ++ Z₁ = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e₁
    obtain ⟨w, a1, a2, a3, a4⟩ := h₂ (by simpa using hne) α β hαβ
    refine ⟨w, a1, a2, a3, fun l r b hl hb => ?_⟩
    simp only [List.nil_append] at hl hb
    exact (a4 l r b (fun a ha => ⟨(hl a ha).1, (hl a ha).2.1, fun x hx => ⟨((hl a ha).2.2 x hx).2.1,
        ((hl a ha).2.2 x hx).2.2.1⟩⟩) fun z hz => ⟨(hb z hz).2.1, (hb z hz).2.2.1⟩).after hg
      (station_in (Q := fun x => x ≠ u ∧ ¬ Touched p₁ x) a1 (fun a ha => ⟨hA₂ a ha, fun x hx =>
        ⟨((hl a ha).2.2 x hx).1, ((hl a ha).2.2 x hx).2.2.2⟩⟩) fun z hz => ⟨(hb z hz).1, (hb z hz).2.2.2⟩)
      (station_out (Q := fun x => x ≠ u ∧ x ≠ v) a1 (fun a ha x hx =>
        ⟨((hl a ha).2.2 x hx).1, ((hl a ha).2.2 x hx).2.1⟩) fun z hz => ⟨hZ₂ z hz, (hb z hz).1, (hb z hz).2.1⟩)
  by_cases e₂ : A₂ ++ Z₂ = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e₂
    obtain ⟨w, a1, a2, a3, a4⟩ := h₁ e₁ α β hαβ
    simp only [List.append_nil]
    refine ⟨w, a1, a2, a3, fun l r b hl hb => ?_⟩
    exact (a4 l r b (fun a ha => ⟨(hl a ha).1, (hl a ha).2.1, fun x hx => ⟨((hl a ha).2.2 x hx).1,
        ((hl a ha).2.2 x hx).2.2.2⟩⟩) fun z hz => ⟨(hb z hz).1, (hb z hz).2.2.2⟩).before hg
      (station_out (Q := fun x => x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x) a1 (fun a ha x hx =>
        ⟨((hl a ha).2.2 x hx).1, ((hl a ha).2.2 x hx).2.1, ((hl a ha).2.2 x hx).2.2.1⟩) fun z hz =>
          ⟨hZ₁ z hz, (hb z hz).1, (hb z hz).2.1, (hb z hz).2.2.1⟩)
  obtain ⟨δ, hαδ, hδβ⟩ := exists_third α β
  obtain ⟨w₁, a1, a2, a3, a4⟩ := h₁ e₁ α δ hαδ
  obtain ⟨w₂, b1, b2, b3, b4⟩ := h₂ e₂ δ β hδβ
  have hw₁ : w₁ ≠ [] := by
    rintro rfl
    simp at a2
  refine ⟨w₁ ++ w₂, ?_, ?_, ?_, fun l r b hl hb => ?_⟩
  · rw [List.map_append, List.map_append, List.map_append]
    refine (a1.append b1).trans ?_
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  · rw [List.map_append, List.head?_append, a2]
    rfl
  · obtain ⟨t, ht'⟩ := List.head?_eq_some_iff.1 b2
    rw [ht'] at b3
    rw [List.map_append, ht', List.append_assoc]
    exact List.isChain_split.2 ⟨a3, b3⟩
  · have hl₁ := fun a (ha : a ∈ A₁) => hl a (List.mem_append_left _ ha)
    have hl₂ := fun a (ha : a ∈ A₂) => hl a (List.mem_append_right _ ha)
    have hb₁ := fun a (ha : a ∈ Z₁) => hb a (List.mem_append_left _ ha)
    have hb₂ := fun a (ha : a ∈ Z₂) => hb a (List.mem_append_right _ ha)
    exact (a4 l r b (fun a ha => ⟨(hl₁ a ha).1, (hl₁ a ha).2.1, fun x hx => ⟨((hl₁ a ha).2.2 x hx).1,
        ((hl₁ a ha).2.2 x hx).2.2.2⟩⟩) fun z hz => ⟨(hb₁ z hz).1, (hb₁ z hz).2.2.2⟩).append
      (b4 l r b (fun a ha => ⟨(hl₂ a ha).1, (hl₂ a ha).2.1, fun x hx => ⟨((hl₂ a ha).2.2 x hx).2.1,
        ((hl₂ a ha).2.2 x hx).2.2.1⟩⟩) fun z hz => ⟨(hb₂ z hz).2.1, (hb₂ z hz).2.2.1⟩) hg hαδ hδβ hw₁ b2 hu
      (station_out (Q := fun x => x ≠ u ∧ x ≠ v ∧ ¬ Touched p₂ x) a1 (fun a ha x hx =>
        ⟨((hl₁ a ha).2.2 x hx).1, ((hl₁ a ha).2.2 x hx).2.1, ((hl₁ a ha).2.2 x hx).2.2.1⟩) fun z hz =>
          ⟨hZ₁ z hz, (hb₁ z hz).1, (hb₁ z hz).2.1, (hb₁ z hz).2.2.1⟩)
      (station_even a1 fun a ha => (hl₁ a ha).2.1)
      (station_in (Q := fun x => x ≠ u ∧ ¬ Touched p₁ x) b1 (fun a ha => ⟨hA₂ a ha, fun x hx =>
        ⟨((hl₂ a ha).2.2 x hx).1, ((hl₂ a ha).2.2 x hx).2.2.2⟩⟩) fun z hz => ⟨(hb₂ z hz).1, (hb₂ z hz).2.2.2⟩)
      (station_out (Q := fun x => x ≠ u ∧ x ≠ v) b1 (fun a ha x hx =>
        ⟨((hl₂ a ha).2.2 x hx).1, ((hl₂ a ha).2.2 x hx).2.1⟩) fun z hz => ⟨hZ₂ z hz, (hb₂ z hz).1, (hb₂ z hz).2.1⟩)

/-- **An exit at the site `v` of the last gate** is put at the end of the tour. -/
theorem exit (hg : IsGate g u v) (h : A ++ Z ≠ [] → OpenStage (g :: p) u A Z fun f => f = some g)
    (hZ : ∀ z ∈ Z, z ≠ u ∧ z ≠ v) : OpenStage (g :: p) u A (Z ++ [v]) fun _ => True := by
  intro α β hαβ
  have hv : Touched (g :: p) v := touched_cons.2 (Or.inl ((hg.onGate_iff v).2 (Or.inr rfl)))
  have hv' : ∀ x, ¬ Touched (g :: p) x → x ≠ v := by
    rintro x hx rfl
    exact hx hv
  by_cases e : A ++ Z = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e
    exact ⟨[(α, .inr v)], by simp, rfl, by simpa using hαβ, fun l r b _ hb =>
      TourRun.single_exit hg (hb v (by simp)) rfl rfl rfl rfl⟩
  obtain ⟨δ, hαδ, hδβ⟩ := exists_third α β
  obtain ⟨w, a1, a2, a3, a4⟩ := h e α δ hαδ
  have hw : w ≠ [] := by
    rintro rfl
    simp at a2
  refine ⟨w ++ [(δ, .inr v)], ?_, ?_, ?_, fun l r b hl hb => ?_⟩
  · rw [List.map_append, List.map_append, ← List.append_assoc]
    exact a1.append_right _
  · rw [List.map_append, List.head?_append, a2]
    rfl
  · rw [List.map_append, List.append_assoc]
    exact List.isChain_split.2 ⟨a3, by simpa using hδβ⟩
  · have hb₁ := fun a (ha : a ∈ Z) => hb a (List.mem_append_left _ ha)
    exact (a4 l r b hl hb₁).exit hg hαδ hδβ hw hv
      (station_out (Q := fun x => x ≠ u ∧ x ≠ v) a1 (fun a ha x hx =>
        ⟨((hl a ha).2.2 x hx).1, hv' x ((hl a ha).2.2 x hx).2⟩) fun z hz =>
          ⟨hZ z hz, (hb₁ z hz).1, hv' _ (hb₁ z hz).2⟩) (hb v (by simp)) rfl rfl rfl rfl

/-- There is no gate. Then the only station is the entry at `u`. -/
theorem no_gate (hA : A.Nodup) (hA' : ∀ a ∈ A, a = u ∨ Touched [] a) (hZ : ∀ z ∈ Z, z ≠ u ∧ Touched [] z)
    (hne : A ++ Z ≠ []) : OpenStage ([] : List (Edge n)) u A Z fun _ => True := by
  have h0 : ∀ x : Fin n, ¬ Touched [] x := by simp [Touched]
  have hZ0 : Z = [] := List.eq_nil_iff_forall_not_mem.2 fun z hz => h0 z (hZ z hz).2
  subst hZ0
  have hA1 : ∀ a ∈ A, a = u := fun a ha => (hA' a ha).resolve_right (h0 a)
  have hA0 : A = [u] := by
    cases A with
    | nil => simp at hne
    | cons a t =>
      have h1 := hA1 a (by simp)
      subst h1
      have h2 : t = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
        (List.nodup_cons.1 hA).1 (hA1 x (List.mem_cons_of_mem _ hx) ▸ hx)
      rw [h2]
  subst hA0
  intro α β hαβ
  exact ⟨[(α, .inl u)], by simp, rfl, by simpa using hαβ, fun l r b _ _ => TourRun.single_entry rfl rfl⟩

end OpenStage

/-! ## The depth-first search -/

/-- A list is divided into the elements with a property and the others. -/
private theorem exists_split {κ : Type*} (P : κ → Prop) (t : List κ) : ∃ t₁ t₂ : List κ, (t₁ ++ t₂).Perm t ∧
    (∀ x ∈ t₁, P x) ∧ ∀ x ∈ t₂, ¬ P x := by
  classical
  refine ⟨t.filter fun x => decide (P x), t.filter fun x => !decide (P x), List.filter_append_perm _ _, ?_, ?_⟩
  · intro x hx
    simpa using (List.mem_filter.1 hx).2
  · intro x hx
    simpa using (List.mem_filter.1 hx).2

theorem exists_stage_aux (N : ℕ) : ∀ W : List (Edge n), W.length ≤ N → ∀ u : Fin n, ∃ p r : List (Edge n),
    Reorder W (r ++ p) ∧ (∀ e ∈ r, ¬ OnGate e u) ∧ ∀ A Z : List (Fin n), A.Nodup → Z.Nodup →
      (∀ a ∈ A, a = u ∨ Touched p a) → (∀ z ∈ Z, z ≠ u ∧ Touched p z) → A ++ Z ≠ [] →
        OpenStage p u A Z fun _ => True := by
  have h0 : ∀ u : Fin n, ∃ p r : List (Edge n), Reorder [] (r ++ p) ∧ (∀ e ∈ r, ¬ OnGate e u) ∧
      ∀ A Z : List (Fin n), A.Nodup → Z.Nodup → (∀ a ∈ A, a = u ∨ Touched p a) → (∀ z ∈ Z, z ≠ u ∧ Touched p z) →
        A ++ Z ≠ [] → OpenStage p u A Z fun _ => True := fun u =>
    ⟨[], [], .refl _, by simp, fun A Z hA _ hA' hZ hne => OpenStage.no_gate hA hA' hZ hne⟩
  induction N with
  | zero =>
    intro W hW u
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hW)]
    exact h0 u
  | succ N ih =>
    intro W hW u
    cases W with
    | nil => exact h0 u
    | cons g U =>
      have hU : U.length ≤ N := Nat.le_of_succ_le_succ hW
      obtain ⟨p₁, r₁, h1, h2, h3⟩ := ih U hU u
      by_cases hgu : OnGate g u
      swap
      · exact ⟨p₁, g :: r₁, h1.cons g, fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ hgu) (h2 e), h3⟩
      obtain ⟨v, hg⟩ : ∃ v, IsGate g u v :=
        hgu.elim (fun h => ⟨g.1.2, Or.inl ⟨h, rfl⟩⟩) fun h => ⟨g.1.1, Or.inr ⟨h, rfl⟩⟩
      have hlen := h1.perm.length_eq
      rw [List.length_append] at hlen
      obtain ⟨p₂, r₂, k1, k2, k3⟩ := ih r₁ (by omega) v
      have hr₂ : ∀ e ∈ r₂, ¬ OnGate e u := fun e he => h2 e (k1.perm.mem_iff.2 (List.mem_append_left _ he))
      have hp₂ : ¬ Touched p₂ u := fun ⟨e, he, hu⟩ =>
        h2 e (k1.perm.mem_iff.2 (List.mem_append_right _ he)) hu
      refine ⟨g :: (p₂ ++ p₁), r₂, ?_, hr₂, ?_⟩
      · refine ((h1.trans (k1.append_right p₁)).cons g).trans ?_
        rw [List.append_assoc]
        refine Reorder.cons_append_comm (fun f hf => not_touches_of_onGate fun x hx => ?_) _
        rcases (hg.onGate_iff x).1 hx with rfl | rfl
        · exact hr₂ f hf
        · exact k2 f hf
      · intro A Z hA hZ hA' hZ' hne
        simp only [touched_join hg] at hA' hZ'
        obtain ⟨A₁, A₂, a1, a2, a3⟩ := exists_split (fun a => a = u ∨ Touched p₁ a) A
        obtain ⟨Z₀, Z₃, b1, b2, b3⟩ := exists_split (fun z => z ≠ v) Z
        obtain ⟨Z₂, Z₁, c1, c2, c3⟩ := exists_split (fun z => Touched p₂ z) Z₀
        have hAn := a1.nodup_iff.2 hA
        have hZn := b1.nodup_iff.2 hZ
        have hZ₀n := c1.nodup_iff.2 hZn.of_append_left
        have mA₁ : ∀ a ∈ A₁, a ∈ A := fun a ha => a1.mem_iff.1 (List.mem_append_left _ ha)
        have mA₂ : ∀ a ∈ A₂, a ∈ A := fun a ha => a1.mem_iff.1 (List.mem_append_right _ ha)
        have mZ₀ : ∀ a ∈ Z₀, a ∈ Z := fun a ha => b1.mem_iff.1 (List.mem_append_left _ ha)
        have mZ₁ : ∀ a ∈ Z₁, a ∈ Z₀ := fun a ha => c1.mem_iff.1 (List.mem_append_right _ ha)
        have mZ₂ : ∀ a ∈ Z₂, a ∈ Z₀ := fun a ha => c1.mem_iff.1 (List.mem_append_left _ ha)
        have hj : A ++ Z₀ ≠ [] → OpenStage (g :: (p₂ ++ p₁)) u A Z₀ fun f => f = some g := by
          intro hne'
          refine (OpenStage.join (A₁ := A₁) (A₂ := A₂) (Z₁ := Z₁) (Z₂ := Z₂) hg
            (h3 A₁ Z₁ hAn.of_append_left hZ₀n.of_append_right a2 fun z hz => ?_)
            (k3 A₂ Z₂ hAn.of_append_right hZ₀n.of_append_left (fun a ha => ?_) fun z hz => ?_) ?_ hp₂ (fun a ha => ?_)
            (fun z hz => ?_) fun z hz => ?_).perm a1 (List.perm_append_comm.trans c1)
          · have h4 := hZ' z (mZ₀ z (mZ₁ z hz))
            have h5 := b2 z (mZ₁ z hz)
            have h6 := c3 z hz
            tauto
          · have h4 := hA' a (mA₂ a ha)
            have h5 := a3 a ha
            tauto
          · exact ⟨b2 z (mZ₂ z hz), c2 z hz⟩
          · intro h4
            have h5 := congrArg List.length h4
            have h6 := a1.length_eq
            have h7 := c1.length_eq
            simp only [List.length_append, List.length_nil] at h5 h6 h7
            apply hne'
            rw [← List.length_eq_zero_iff, List.length_append]
            omega
          · have h5 := a3 a ha
            tauto
          · exact ⟨(hZ' z (mZ₀ z (mZ₁ z hz))).1, b2 z (mZ₁ z hz), c3 z hz⟩
          · exact ⟨(hZ' z (mZ₀ z (mZ₂ z hz))).1, b2 z (mZ₂ z hz)⟩
        have h3' : ∀ z ∈ Z₃, z = v := fun z hz => not_not.1 (b3 z hz)
        have hn3 := hZn.of_append_right
        cases Z₃ with
        | nil =>
          rw [List.append_nil] at b1
          refine ((hj ?_).perm (List.Perm.refl A) b1).mono fun _ _ => trivial
          rintro h4
          obtain ⟨h5, h6⟩ := List.append_eq_nil_iff.1 h4
          subst h5 h6
          exact hne (List.append_eq_nil_iff.2 ⟨rfl, List.nil_perm.1 b1⟩)
        | cons z t =>
          have h1 := h3' z (by simp)
          subst h1
          have h2 : t = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
            (List.nodup_cons.1 hn3).1 (h3' x (List.mem_cons_of_mem _ hx) ▸ hx)
          subst h2
          exact (OpenStage.exit hg hj fun z hz => ⟨(hZ' z (mZ₀ z hz)).1, b2 z hz⟩).perm (List.Perm.refl A) b1

/-! ## The statement -/

/-- **One stage of the reading.** The gates `p`, which contain all gates of `W` on the site `u`, are read before the
others. For all sites `A` where threads come in and all sites `Z` where threads go out there is a tour through all of
them, with three classes, such that the threads of each class can be read through `p` with at most four events for each
station. The classes before the first station and after the last one can be prescribed. The classes do not depend on
what is attached at the stations (`l`, `r`, `b`), nor on the other threads `F`, which rest. -/
theorem exists_stage (W : List (Edge n)) (u : Fin n) : ∃ p r : List (Edge n), Reorder W (r ++ p) ∧
    (∀ e ∈ r, ¬ OnGate e u) ∧ ∀ A Z : List (Fin n), A.Nodup → Z.Nodup → (∀ a ∈ A, a = u ∨ Touched p a) →
      (∀ z ∈ Z, z ≠ u ∧ Touched p z) → A ++ Z ≠ [] → ∀ α β : Fin 3, α ≠ β →
        ∃ w : List (Fin 3 × (Fin n ⊕ Fin n)), (w.map Prod.snd).Perm (A.map Sum.inl ++ Z.map Sum.inr) ∧
          (w.map Prod.fst).head? = some α ∧ (w.map Prod.fst ++ [β]).IsChain (· ≠ ·) ∧
          ∀ (l r : Fin n → List (Fin n)) (b : Fin n → Fin n), (∀ a ∈ A, Even (l a).length ∧ Even (r a).length ∧
              ∀ x ∈ l a ++ r a, x ≠ u ∧ ¬ Touched p x) → (∀ z ∈ Z, b z ≠ u ∧ ¬ Touched p (b z)) →
            ∀ (c : Fin 3) (F : List (Thread n)) (i : ℕ), i < 3 → (∀ x ∈ threadSites F, x ≠ u ∧ ¬ Touched p x) →
              ∀ f, ∃ k f', k ≤ 4 * (A.length + Z.length) ∧
                Run ⟨atLevel i (tourIn (station l r b) c w) ++ F, none, f⟩ p k
                  ⟨atLevel (i + 1) (tourOut (station l r b) c w) ++ F, none, f'⟩ := by
  obtain ⟨p, r, h1, h2, h3⟩ := exists_stage_aux W.length W le_rfl u
  refine ⟨p, r, h1, h2, fun A Z hA hZ hA' hZ' hne α β hαβ => ?_⟩
  obtain ⟨w, a1, a2, a3, a4⟩ := h3 A Z hA hZ hA' hZ' hne α β hαβ
  refine ⟨w, a1, a2, a3, fun l r b hl hb c F i hi hF f => ?_⟩
  obtain ⟨k, f', hk, -, h4⟩ := (a4 l r b hl hb).closed c F i hi hF f
  refine ⟨k, f', ?_, ?_⟩
  · have h5 := a1.length_eq
    simp only [List.length_map, List.length_append] at h5
    omega
  · rw [tourIn_eq_links, tourOut_eq_links]
    exact h4

end StrongKDesign

end
