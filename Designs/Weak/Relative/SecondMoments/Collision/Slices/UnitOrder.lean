import Designs.Weak.Relative.SecondMoments.Collision.Slices.RandomListing
import Designs.Weak.Relative.SecondMoments.Collision.UnitAverage

/-!
# A random order of the units, from several orders of the sites

`P` is a partition of the sites into units, each a single site, a set with at least `c` sites or the set of all sites,
and `F 0, …, F (K-1)` are orders of the sites, `K ≤ c`. `exists_unit_order` gives a random order of the units which has
few colour changes for every colouring `col` of the units that is close to a set `B` of sites, as soon as `B` is close
to sets `A j` with few cuts along `F j`.

Every unit gets `K` sites, its portals, one for each `j`; they are different if the unit has at least `c` sites
(`exists_portals`). The units in the order in which their `j`-th portals occur in `F j` form a path. If the `j`-th
portals of two neighbouring units have the colours of their units in `A j`, and the colours differ, then `A j` has a cut
along `F j` between them. So the path has at most `cuts (F j) (A j)` colour changes, and two more for every unit whose
`j`-th portal has the wrong colour in `A j` (`colourChanges_partList_le`). Such a portal is in `Z`, or it is a misfit of
the colouring. A site is a portal of a large unit for at most one `j`, so that these units count at most `|Z|` plus the
number of misfits, summed over `j`; a unit that is a single site of `Z` counts `K` times. The random order is the one of
`exists_listLaw` for these `K` paths with equal weights.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

open PathWeight (zcount mem_symmDiff_of_not_iff part_unique sum_zcount_parts choice_injective unitPick unitPairs
  unitPick_choice unitPick_some filterMap_map cuts_filterMap_le)

variable {n : ℕ}

/-- The units, in the order in which their chosen sites occur in `F`. -/
def partList (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) : List P.parts :=
  F.filterMap fun i => if h : ∃ R : P.parts, (s R : Fin n) = i then some h.choose else none

/-- The unit whose chosen site is `i`. -/
def partPick (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) (i : Fin n) : Option P.parts :=
  if h : ∃ R : P.parts, (s R : Fin n) = i then some h.choose else none

theorem partList_eq (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) :
    partList F P s = F.filterMap (partPick P s) := rfl

theorem partPick_choice (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) (R : P.parts) :
    partPick P s (s R) = some R := by
  have hex : ∃ R' : P.parts, (s R' : Fin n) = s R := ⟨R, rfl⟩
  have h1 : hex.choose = R := choice_injective P s hex.choose_spec
  unfold partPick
  rw [dite_eq_left hex, h1]

theorem partPick_none (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) {i : Fin n}
    (h : ¬∃ R : P.parts, (s R : Fin n) = i) : partPick P s i = none := by
  unfold partPick
  exact dite_eq_right h

theorem partPick_some (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) {i : Fin n} {R : P.parts}
    (h : partPick P s i = some R) : (s R : Fin n) = i := by
  by_cases hex : ∃ R' : P.parts, (s R' : Fin n) = i
  · obtain ⟨R', hR'⟩ := hex
    have h1 : partPick P s i = some R' := by
      rw [← hR']
      exact partPick_choice P s R'
    have h2 : R' = R := Option.some.inj (h1.symm.trans h)
    rw [← h2]
    exact hR'
  · have h1 : none = some R := (partPick_none P s hex).symm.trans h
    cases h1

theorem partList_spec {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) :
    (partList F P s).Nodup ∧ ∀ R : P.parts, R ∈ partList F P s := by
  rw [partList_eq]
  constructor
  · apply List.Nodup.filterMap _ hF.1
    intro i i' R hR hR'
    exact (partPick_some P s hR).symm.trans (partPick_some P s hR')
  · intro R
    exact List.mem_filterMap.2 ⟨(s R : Fin n), hF.2 _, partPick_choice P s R⟩

theorem sum_partList {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P)
    (f : P.parts → ℕ) : ((partList F P s).map f).sum = ∑ R : P.parts, f R := by
  obtain ⟨hn, hm⟩ := partList_spec hF P s
  have hp : (partList F P s).Perm (Finset.univ : Finset P.parts).toList :=
    (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).2 fun R =>
      ⟨fun _ => Finset.mem_toList.2 (Finset.mem_univ R), fun _ => hm R⟩
  have h1 : ((partList F P s).map f).sum = ((Finset.univ : Finset P.parts).toList.map f).sum := (hp.map f).sum_eq
  rw [h1]
  exact Finset.sum_map_toList _ _

/-- The chosen sites, in the order of `F`. -/
theorem partList_map_site (F : List (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (s : Choice P) :
    (partList F P s).map (fun R : P.parts => (s R : Fin n)) = (unitPairs F P s).map Prod.snd := by
  have h1 : ∀ i, (partPick P s i).map (fun R : P.parts => (s R : Fin n)) = (unitPick P s i).map Prod.snd := by
    intro i
    by_cases hex : ∃ R : P.parts, (s R : Fin n) = i
    · obtain ⟨R, hR⟩ := hex
      have h2 : partPick P s i = some R := by
        rw [← hR]
        exact partPick_choice P s R
      have h3 : unitPick P s i = some ((R : Finset (Fin n)), (s R : Fin n)) := by
        rw [← hR]
        exact unitPick_choice P s R
      exact (congrArg (Option.map fun R : P.parts => (s R : Fin n)) h2).trans (congrArg (Option.map Prod.snd) h3).symm
    · have h2 : partPick P s i = none := partPick_none P s hex
      have h3 : unitPick P s i = none := by
        unfold unitPick
        exact dite_eq_right hex
      exact (congrArg (Option.map fun R : P.parts => (s R : Fin n)) h2).trans (congrArg (Option.map Prod.snd) h3).symm
  have h2 : (F.filterMap (partPick P s)).map (fun R : P.parts => (s R : Fin n)) =
      F.filterMap fun i => (unitPick P s i).map Prod.snd := filterMap_map h1 F
  have h3 : (F.filterMap (unitPick P s)).map Prod.snd = F.filterMap fun i => (unitPick P s i).map Prod.snd :=
    filterMap_map (fun _ => rfl) F
  exact h2.trans h3.symm

/-! ## The edges between neighbours of a list -/

theorem reachable_of_listEdges {V : Type} {S : Set (Sym2 V)} : ∀ (l : List V) (a : V),
    (∀ z ∈ Rqc.listEdges (a :: l), z ∈ S) → ∀ x ∈ a :: l, (SimpleGraph.fromEdgeSet S).Reachable a x
  | [], a, _, x, hx => by
    have h : x = a := by simpa using hx
    subst h
    exact SimpleGraph.Reachable.refl _
  | b :: l, a, hS, x, hx => by
    rcases List.mem_cons.1 hx with h | h
    · subst h
      exact SimpleGraph.Reachable.refl _
    · have h1 : s(a, b) ∈ S := hS s(a, b) (by
        rw [Rqc.listEdges_cons_cons]
        exact List.mem_cons_self)
      have h2 := reachable_of_listEdges l b (fun z hz => hS z (by
        rw [Rqc.listEdges_cons_cons]
        exact List.mem_cons_of_mem _ hz)) x h
      by_cases hab : a = b
      · rw [hab]
        exact h2
      · have h3 : (SimpleGraph.fromEdgeSet S).Adj a b := (SimpleGraph.fromEdgeSet_adj _).2 ⟨h1, hab⟩
        exact h3.reachable.trans h2

/-- The edges between neighbours of a list of all units connect all units. -/
theorem connected_listEdges {V : Type} [DecidableEq V] [Nonempty V] {L : List V} (hL : ∀ x, x ∈ L) :
    (SimpleGraph.fromEdgeSet ((Rqc.listEdges L).toFinset : Set (Sym2 V))).Connected := by
  refine (SimpleGraph.connected_iff _).2 ⟨?_, inferInstance⟩
  cases L with
  | nil =>
    intro u v
    have h := hL u
    simp at h
  | cons a l =>
    have h : ∀ x, (SimpleGraph.fromEdgeSet
        ((Rqc.listEdges (a :: l)).toFinset : Set (Sym2 V))).Reachable a x := fun x =>
      reachable_of_listEdges l a (fun z hz => Finset.mem_coe.2 (List.mem_toFinset.2 hz)) x (hL x)
    exact fun u v => (h u).symm.trans (h v)

theorem colourChanges_step {α : Type} (a b : α) (L : List α) (col : α → Bool) :
    colourChanges (a :: b :: L) col = (if col a = col b then 0 else 1) + colourChanges (b :: L) col := rfl

theorem card_crosses_listEdges_le {V : Type} [DecidableEq V] (L : List V) (col : V → Bool) :
    ((Rqc.listEdges L).toFinset.filter fun e => crosses col e = true).card ≤ colourChanges L col := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      rw [colourChanges_step]
      by_cases h : col a = col b
      · have hs : ((Rqc.listEdges (a :: b :: L)).toFinset.filter fun e => crosses col e = true) ⊆
            (Rqc.listEdges (b :: L)).toFinset.filter fun e => crosses col e = true := by
          intro e he
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he
          rw [List.mem_toFinset, Rqc.listEdges_cons_cons, List.mem_cons] at h2
          rcases h2 with h2 | h2
          · rw [h2, crosses_mk] at h3
            exact absurd h (by simpa using h3)
          · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 h2, h3⟩
        rw [ite_eq_left h, Nat.zero_add]
        exact (Finset.card_le_card hs).trans ih
      · have hs : ((Rqc.listEdges (a :: b :: L)).toFinset.filter fun e => crosses col e = true) ⊆
            insert s(a, b) ((Rqc.listEdges (b :: L)).toFinset.filter fun e => crosses col e = true) := by
          intro e he
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he
          rw [List.mem_toFinset, Rqc.listEdges_cons_cons, List.mem_cons] at h2
          rcases h2 with h2 | h2
          · exact Finset.mem_insert.2 (Or.inl h2)
          · exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨List.mem_toFinset.2 h2, h3⟩))
        rw [ite_eq_right h, Nat.add_comm]
        exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1))

/-! ## Colour changes along the chosen sites -/

/-- `1` if the site `g v` does not have the colour of `v` in `A`. -/
def wrongSite {V : Type} (g : V → Fin n) (A : Finset (Fin n)) (col : V → Bool) (v : V) : ℕ :=
  if ¬(g v ∈ A ↔ col v = true) then 1 else 0

theorem bool_eq_of_iff : ∀ x y : Bool, (x = true ↔ y = true) → x = y := by decide

theorem change_le_wrongSite {V : Type} (g : V → Fin n) (A : Finset (Fin n)) (col : V → Bool) (a b : V) :
    (if col a = col b then 0 else 1 : ℕ) ≤
      (if g a ∈ A ↔ g b ∈ A then 0 else 1) + wrongSite g A col a + wrongSite g A col b := by
  by_cases h : col a = col b
  · rw [ite_eq_left h]
    exact Nat.zero_le _
  · rw [ite_eq_right h]
    by_cases ha : g a ∈ A ↔ col a = true
    · by_cases hb : g b ∈ A ↔ col b = true
      · have h1 : ¬(g a ∈ A ↔ g b ∈ A) := fun h2 =>
          h (bool_eq_of_iff _ _ (ha.symm.trans (h2.trans hb)))
        rw [ite_eq_right h1, Nat.add_assoc]
        exact Nat.le_add_right _ _
      · have h1 : wrongSite g A col b = 1 := ite_eq_left hb
        rw [h1]
        exact Nat.le_add_left _ _
    · have h1 : wrongSite g A col a = 1 := ite_eq_left ha
      rw [h1]
      exact (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _)

theorem colourChanges_cons_le_cuts {V : Type} (g : V → Fin n) (A : Finset (Fin n)) (col : V → Bool) :
    ∀ (L : List V) (a : V), colourChanges (a :: L) col + wrongSite g A col a ≤
      cuts ((a :: L).map g) A + 2 * ((a :: L).map (wrongSite g A col)).sum
  | [], a => by
    have h1 : colourChanges [a] col = 0 := rfl
    have h2 : ([a].map (wrongSite g A col)).sum = wrongSite g A col a := by simp
    rw [h1, h2]
    omega
  | b :: L, a => by
    have ih := colourChanges_cons_le_cuts g A col L b
    have h1 := change_le_wrongSite g A col a b
    have h2 : cuts ((a :: b :: L).map g) A = (if g a ∈ A ↔ g b ∈ A then 0 else 1) + cuts ((b :: L).map g) A := rfl
    have h3 : ((a :: b :: L).map (wrongSite g A col)).sum =
        wrongSite g A col a + ((b :: L).map (wrongSite g A col)).sum := by
      rw [List.map_cons, List.sum_cons]
    have key : ∀ x y p r d e m : ℕ, x ≤ y + p + r → d + r ≤ e + 2 * m → x + d + p ≤ y + e + 2 * (p + m) := by
      intro x y p r d e m h4 h5
      omega
    rw [colourChanges_step, h2, h3]
    exact key _ _ _ _ _ _ _ h1 ih

theorem colourChanges_le_cuts_map {V : Type} (g : V → Fin n) (A : Finset (Fin n)) (col : V → Bool) (L : List V) :
    colourChanges L col ≤ cuts (L.map g) A + 2 * (L.map (wrongSite g A col)).sum := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons a L => exact (Nat.le_add_right _ _).trans (colourChanges_cons_le_cuts g A col L a)

/-- Colour changes of the units along one order of the sites. -/
theorem colourChanges_partList_le {F : List (Fin n)} (hF : IsOrder F) (P : Finpartition (univ : Finset (Fin n)))
    (s : Choice P) (A : Finset (Fin n)) (col : P.parts → Bool) :
    colourChanges (partList F P s) col ≤
      cuts F A + 2 * (univ.filter fun R : P.parts => ¬((s R : Fin n) ∈ A ↔ col R = true)).card := by
  have h1 := colourChanges_le_cuts_map (fun R : P.parts => (s R : Fin n)) A col (partList F P s)
  have h2 : cuts ((partList F P s).map fun R : P.parts => (s R : Fin n)) A ≤ cuts F A := by
    rw [partList_map_site]
    exact cuts_filterMap_le (f := unitPick P s) (fun i p hp => (unitPick_some P s hp).2) A F
  have h3 : (univ.filter fun R : P.parts => ¬((s R : Fin n) ∈ A ↔ col R = true)).card =
      ∑ R : P.parts, wrongSite (fun R : P.parts => (s R : Fin n)) A col R := Finset.card_filter _ _
  rw [sum_partList hF P s] at h1
  rw [h3]
  exact h1.trans (Nat.add_le_add_right h2 _)

theorem exists_portal_map (S : Finset (Fin n)) (hS : S.Nonempty) (K : ℕ) :
    ∃ f : Fin K → S, K ≤ S.card → Function.Injective f := by
  by_cases h : K ≤ S.card
  · refine ⟨fun j => S.equivFin.symm ⟨j.1, j.2.trans_le h⟩, fun _ i j hij => ?_⟩
    have h1 := S.equivFin.symm.injective hij
    exact Fin.ext (Fin.mk.inj_iff.1 h1)
  · obtain ⟨i, hi⟩ := hS
    exact ⟨fun _ => ⟨i, hi⟩, fun h1 => absurd h1 h⟩

/-- **The portals.** -/
theorem exists_portals (P : Finpartition (univ : Finset (Fin n))) (K : ℕ) :
    ∃ s : Fin K → Choice P, ∀ R : P.parts, K ≤ (R : Finset (Fin n)).card →
      Function.Injective fun j => (s j R : Fin n) := by
  have h : ∀ R : P.parts, ∃ f : Fin K → (R : Finset (Fin n)),
      K ≤ (R : Finset (Fin n)).card → Function.Injective f := fun R =>
    exists_portal_map (R : Finset (Fin n)) (P.nonempty_of_mem_parts R.2) K
  choose f hf using h
  exact ⟨fun j R => f R j, fun R hR i j hij => hf R hR (Subtype.ext hij)⟩

/-! ## The number of portals of the wrong colour -/

theorem mem_or_misfit {B Z A : Finset (Fin n)} (hA : symmDiff B A ⊆ Z) {c : Bool} {i : Fin n}
    (h : ¬(i ∈ A ↔ c = true)) : i ∈ Z ∨ ¬(i ∈ B ↔ c = true) := by
  by_cases h1 : i ∈ B ↔ c = true
  · exact Or.inl (hA (mem_symmDiff_of_not_iff fun h2 => h (h2.symm.trans h1)))
  · exact Or.inr h1

/-- The portals of one unit `S`. -/
theorem card_wrong_portals_le {K : ℕ} {S B Z : Finset (Fin n)} {A : Fin K → Finset (Fin n)} {c : Bool}
    {t : Fin K → Fin n} (ht : ∀ j, t j ∈ S) (hS : S.card = 1 ∧ misfits B S c = 0 ∨ Function.Injective t)
    (hA : ∀ j, symmDiff B (A j) ⊆ Z) :
    (univ.filter fun j => ¬(t j ∈ A j ↔ c = true)).card ≤
      zcount Z S + misfits B S c + K * (Z.filter fun z => ({z} : Finset (Fin n)) = S).card := by
  rcases hS with ⟨h1, h0⟩ | hinj
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1
    by_cases hz : z ∈ Z
    · have h2 : 0 < (Z.filter fun z' => ({z'} : Finset (Fin n)) = {z}).card :=
        Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, rfl⟩⟩
      have h3 : (univ.filter fun j => ¬(t j ∈ A j ↔ c = true)).card ≤ K := by
        exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin K))
      exact (h3.trans (Nat.le_mul_of_pos_right K h2)).trans (Nat.le_add_left _ _)
    · have h2 : (univ.filter fun j => ¬(t j ∈ A j ↔ c = true)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j _ hj => ?_
        have h3 : t j = z := Finset.mem_singleton.1 (ht j)
        rcases mem_or_misfit (hA j) hj with h4 | h4
        · rw [h3] at h4
          exact hz h4
        · have h5 : t j ∈ ({z} : Finset (Fin n)).filter fun i => ¬(i ∈ B ↔ c = true) :=
            Finset.mem_filter.2 ⟨ht j, h4⟩
          have h6 : 0 < misfits B {z} c := Finset.card_pos.2 ⟨t j, h5⟩
          omega
      rw [h2, Finset.card_empty]
      exact Nat.zero_le _
  · have hs : (univ.filter fun j => ¬(t j ∈ A j ↔ c = true)).image t ⊆
        (S.filter fun i => i ∈ Z) ∪ S.filter fun i => ¬(i ∈ B ↔ c = true) := by
      intro i hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hi
      have h1 := mem_or_misfit (hA j) (Finset.mem_filter.1 hj).2
      rw [← hji]
      rcases h1 with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht j, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ht j, h1⟩)
    have h2 : (S.filter fun i => i ∈ Z).card = zcount Z S := Finset.card_filter _ _
    have h3 : (S.filter fun i => ¬(i ∈ B ↔ c = true)).card = misfits B S c := rfl
    have h4 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ hinj, h2, h3] at h4
    exact h4.trans (Nat.le_add_right _ _)

/-- The number of sites of `Z` that are units by themselves. -/
theorem sum_single_parts (P : Finpartition (univ : Finset (Fin n))) (Z : Finset (Fin n)) :
    ∑ S ∈ P.parts, (Z.filter fun z => ({z} : Finset (Fin n)) = S).card = (Z.filter fun z => {z} ∈ P.parts).card := by
  have h1 : ∑ S ∈ P.parts, (Z.filter fun z => ({z} : Finset (Fin n)) = S).card =
      ∑ S ∈ P.parts, ∑ z ∈ Z, if ({z} : Finset (Fin n)) = S then 1 else 0 :=
    Finset.sum_congr rfl fun S _ => Finset.card_filter _ _
  rw [h1, Finset.sum_comm, Finset.card_filter]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_ite_eq P.parts ({z} : Finset (Fin n)) fun _ => 1

/-- The colour changes of all `K` paths together. -/
theorem sum_crosses_partList_le {K : ℕ} {F : Fin K → List (Fin n)} (hF : ∀ j, IsOrder (F j))
    (P : Finpartition (univ : Finset (Fin n))) (s : Fin K → Choice P) {B Z : Finset (Fin n)}
    {A : Fin K → Finset (Fin n)} {col : Finset (Fin n) → Bool} (hA : ∀ j, symmDiff B (A j) ⊆ Z)
    (hs : ∀ S : P.parts, (S : Finset (Fin n)).card = 1 ∧ misfits B S (col S) = 0 ∨
      Function.Injective fun j => (s j S : Fin n)) :
    ∑ j, ((Rqc.listEdges (partList (F j) P (s j))).toFinset.filter
        fun e => crosses (fun S : P.parts => col S) e = true).card ≤
      ∑ j, cuts (F j) (A j) + 2 * (Z.card + ∑ S ∈ P.parts, misfits B S (col S) +
        K * (Z.filter fun z => {z} ∈ P.parts).card) := by
  have h1 : ∀ j, ((Rqc.listEdges (partList (F j) P (s j))).toFinset.filter
        fun e => crosses (fun S : P.parts => col S) e = true).card ≤ cuts (F j) (A j) +
      2 * ∑ S : P.parts, if ¬((s j S : Fin n) ∈ A j ↔ col S = true) then 1 else 0 := by
    intro j
    have h2 := colourChanges_partList_le (hF j) P (s j) (A j) (fun S : P.parts => col S)
    rw [Finset.card_filter] at h2
    exact (card_crosses_listEdges_le _ _).trans h2
  have h2 : ∑ j, ∑ S : P.parts, (if ¬((s j S : Fin n) ∈ A j ↔ col S = true) then 1 else 0 : ℕ) ≤
      Z.card + ∑ S ∈ P.parts, misfits B S (col S) + K * (Z.filter fun z => {z} ∈ P.parts).card := by
    have h3 : ∀ S : P.parts, ∑ j, (if ¬((s j S : Fin n) ∈ A j ↔ col S = true) then 1 else 0 : ℕ) ≤
        zcount Z (S : Finset (Fin n)) + misfits B S (col S) +
          K * (Z.filter fun z => ({z} : Finset (Fin n)) = S).card := by
      intro S
      have h4 := card_wrong_portals_le (t := fun j => (s j S : Fin n)) (fun j => (s j S).2) (hs S) hA
      rw [Finset.card_filter] at h4
      exact h4
    have h5 : ∑ S : P.parts, misfits B S (col S) = ∑ S ∈ P.parts, misfits B S (col S) :=
      Finset.sum_coe_sort P.parts fun S => misfits B S (col S)
    have h6 : ∑ S : P.parts, (Z.filter fun z => ({z} : Finset (Fin n)) = S).card =
        (Z.filter fun z => {z} ∈ P.parts).card :=
      (Finset.sum_coe_sort P.parts fun S => (Z.filter fun z => ({z} : Finset (Fin n)) = S).card).trans
        (sum_single_parts P Z)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun S _ => h3 S).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zcount_parts, h5, h6]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h2) _

/-- The bound for the exponent, in real numbers. -/
theorem sum_cast_le_of_nat {K : ℕ} {X C : Fin K → ℕ} {z N : ℕ} {T : Finset (Finset (Fin n))}
    {m : Finset (Fin n) → ℕ} (h : ∑ j, X j ≤ ∑ j, C j + 2 * (z + ∑ S ∈ T, m S + K * N)) :
    ∑ j, (X j : ℝ) ≤ ∑ j, (C j : ℝ) + 2 * (z : ℝ) + 2 * K * (N : ℝ) + 2 * ∑ S ∈ T, (m S : ℝ) := by
  have h1 : ((∑ j, X j : ℕ) : ℝ) ≤ ((∑ j, C j + 2 * (z + ∑ S ∈ T, m S + K * N) : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at h1
  linarith only [h1]

/-! ## Lists of units as lists of sets -/

/-- The law of the lists `L.map f`. -/
def mapLaw {α β : Type} (ℒ : ListLaw α) (f : α → β) : ListLaw β where
  Λ := ℒ.Λ
  fin := ℒ.fin
  p := ℒ.p
  list := fun l => (ℒ.list l).map f
  nonneg := ℒ.nonneg
  sum_eq_one := ℒ.sum_eq_one

theorem mean_mapLaw {α β : Type} (ℒ : ListLaw α) (f : α → β) (g : List β → ℝ) :
    (mapLaw ℒ f).mean g = ℒ.mean fun L => g (L.map f) := rfl

theorem colourChanges_map_eq {α β : Type} (f : α → β) (col : β → Bool) :
    ∀ L : List α, colourChanges (L.map f) col = colourChanges L fun a => col (f a)
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    have ih := colourChanges_map_eq f col (b :: L)
    show (if col (f a) = col (f b) then 0 else 1) + colourChanges ((b :: L).map f) col =
      (if col (f a) = col (f b) then 0 else 1) + colourChanges (b :: L) fun a => col (f a)
    rw [ih]

theorem colourChanges_const_colour {α : Type} {col : α → Bool} {c : Bool} :
    ∀ L : List α, (∀ x ∈ L, col x = c) → colourChanges L col = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: L, h => by
    have h1 := colourChanges_step a b L col
    have h2 : col a = col b := (h a (by simp)).trans (h b (by simp)).symm
    have h3 := colourChanges_const_colour (b :: L) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [ite_eq_left h2, h3] at h1
    exact h1

/-- **The random order of the units.** -/
theorem exists_unit_order (hn : 1 ≤ n) {K c : ℕ} (hK : 0 < K) (hKc : K ≤ c) {F : Fin K → List (Fin n)}
    (hF : ∀ j, IsOrder (F j)) (P : Finpartition (univ : Finset (Fin n)))
    (hP : ∀ R ∈ P.parts, R.card = 1 ∨ c ≤ R.card ∨ R = univ) :
    ∃ ℒ : ListLaw (Finset (Fin n)), (∀ l, (ℒ.list l).Nodup ∧ ∀ R, R ∈ ℒ.list l ↔ R ∈ P.parts) ∧
      ∀ (B Z : Finset (Fin n)) (A : Fin K → Finset (Fin n)) (col : Finset (Fin n) → Bool) (R : ℝ), 1 ≤ R →
        (∀ j, symmDiff B (A j) ⊆ Z) → (∀ S ∈ P.parts, S.card = 1 → misfits B S (col S) = 0) →
        ℒ.mean (fun U => R ^ colourChanges U col) ≤
          Real.exp ((R ^ 2 - 1) / K * (∑ j, (cuts (F j) (A j) : ℝ) + 2 * (Z.card : ℝ) +
            2 * K * ((Z.filter fun z => {z} ∈ P.parts).card : ℝ) + 2 * ∑ S ∈ P.parts, (misfits B S (col S) : ℝ))) := by
  obtain ⟨s, hs⟩ := exists_portals P K
  have hne : Nonempty P.parts := by
    obtain ⟨S, hS, _⟩ := P.exists_mem (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    exact ⟨⟨S, hS⟩⟩
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hw : ∑ _j : Fin K, (K : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hK0]
  obtain ⟨ℒ, hℒ, hmean⟩ := exists_listLaw (V := P.parts) (w := fun _ : Fin K => (K : ℝ)⁻¹)
    (fun _ => inv_nonneg.2 (Nat.cast_nonneg K)) hw
    (D := fun j => (Rqc.listEdges (partList (F j) P (s j))).toFinset)
    (fun j => connected_listEdges (partList_spec (hF j) P (s j)).2)
  have hlist : ∀ l, ((ℒ.list l).map (Subtype.val : P.parts → Finset (Fin n))).Nodup ∧
      ∀ R, R ∈ (ℒ.list l).map (Subtype.val : P.parts → Finset (Fin n)) ↔ R ∈ P.parts := by
    intro l
    refine ⟨List.Nodup.map Subtype.val_injective (hℒ l).1, fun R => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨S, _, hS⟩ := List.mem_map.1 h
      rw [← hS]
      exact S.2
    · exact List.mem_map.2 ⟨⟨R, h⟩, (hℒ l).2 _, rfl⟩
  refine ⟨mapLaw ℒ Subtype.val, hlist, ?_⟩
  intro B Z A col R hR hA hcol
  have hR2 : 0 ≤ R ^ 2 - 1 := by nlinarith only [hR]
  rw [mean_mapLaw]
  by_cases hU : (univ : Finset (Fin n)) ∈ P.parts
  · -- all sites form one unit
    have h1 : ∀ S ∈ P.parts, S = univ := by
      intro S hS
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hS
      exact part_unique P hS hU hi (Finset.mem_univ i)
    have h2 : ∀ l, R ^ colourChanges ((ℒ.list l).map (Subtype.val : P.parts → Finset (Fin n))) col = 1 := by
      intro l
      have h3 : colourChanges ((ℒ.list l).map (Subtype.val : P.parts → Finset (Fin n))) col = 0 :=
        colourChanges_const_colour (c := col univ) _ fun S hS => congrArg col (h1 S (((hlist l).2 S).1 hS))
      rw [h3, pow_zero]
    have h4 : ℒ.mean (fun L => R ^ colourChanges (L.map (Subtype.val : P.parts → Finset (Fin n))) col) ≤
        ℒ.mean fun _ => 1 := ℒ.mean_mono fun l => (h2 l).le
    rw [ℒ.mean_const] at h4
    refine h4.trans (Real.one_le_exp (mul_nonneg (div_nonneg hR2 (Nat.cast_nonneg K)) ?_))
    positivity
  · have h1 : ∀ S : P.parts, (S : Finset (Fin n)).card = 1 ∧ misfits B S (col S) = 0 ∨
        Function.Injective fun j => (s j S : Fin n) := by
      intro S
      rcases hP S S.2 with h | h | h
      · exact Or.inl ⟨h, hcol S S.2 h⟩
      · exact Or.inr (hs S (hKc.trans h))
      · have h2 : (S : Finset (Fin n)) ∈ P.parts := S.2
        rw [h] at h2
        exact absurd h2 hU
    have h2 := sum_cast_le_of_nat (sum_crosses_partList_le hF P s hA h1)
    have h3 : ℒ.mean (fun L => R ^ colourChanges (L.map (Subtype.val : P.parts → Finset (Fin n))) col) =
        ℒ.mean fun L => R ^ colourChanges L fun S : P.parts => col S :=
      congrArg ℒ.mean (funext fun L => congrArg (fun m : ℕ => R ^ m) (colourChanges_map_eq Subtype.val col L))
    have h4 : (R ^ 2 - 1) * ∑ j : Fin K, (K : ℝ)⁻¹ *
          (((Rqc.listEdges (partList (F j) P (s j))).toFinset.filter
            fun e => crosses (fun S : P.parts => col S) e = true).card : ℝ) =
        (R ^ 2 - 1) / K * ∑ j : Fin K, (((Rqc.listEdges (partList (F j) P (s j))).toFinset.filter
            fun e => crosses (fun S : P.parts => col S) e = true).card : ℝ) := by
      rw [← Finset.mul_sum, ← mul_assoc, div_eq_mul_inv]
    refine (le_of_eq h3).trans ((hmean (fun S : P.parts => col S) R hR).trans (Real.exp_le_exp.2 ?_))
    exact (le_of_eq h4).trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hR2 (Nat.cast_nonneg K)))

end BlockEquilibration.Collision

end
