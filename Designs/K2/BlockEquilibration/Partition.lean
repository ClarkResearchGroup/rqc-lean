import Mathlib

/-!
# Set partitions as setoids

Partitions of the sites are `Setoid`s. `numClasses` counts classes, `t ⊔ pairS u v` merges the
classes of `u` and `v`, and `moveS t u v` moves `u` alone into the class of `v`.
-/

noncomputable section

namespace BlockEquilibration

variable {V : Type*}

/-- The partition whose only non-singleton class is `{a, b}`. -/
def pairS (a b : V) : Setoid V := Relation.EqvGen.setoid (fun x y => x = a ∧ y = b)

/-- Number of classes. -/
def numClasses (s : Setoid V) : ℕ := Nat.card (Quotient s)

variable [DecidableEq V]

/-- The map sending `u` to `v` and fixing everything else. -/
def relabel (u v : V) : V → V := Function.update id u v

/-- `u` alone moves into the class of `v`. -/
def moveS (t : Setoid V) (u v : V) : Setoid V := t.comap (relabel u v)

omit [DecidableEq V] in
theorem pairS_le {a b : V} {t : Setoid V} : pairS a b ≤ t ↔ t a b := by
  constructor
  · intro h
    exact h (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  · intro h x y hxy
    change Relation.EqvGen _ x y at hxy
    induction hxy with
    | rel x y hr => obtain ⟨rfl, rfl⟩ := hr; exact h
    | refl x => exact t.refl x
    | symm x y _ ih => exact t.symm ih
    | trans x y z _ _ ih₁ ih₂ => exact t.trans ih₁ ih₂

omit [DecidableEq V] in
theorem sup_pairS_rel (s : Setoid V) (a b x y : V) :
    (s ⊔ pairS a b) x y ↔ s x y ∨ (s x a ∧ s b y) ∨ (s x b ∧ s a y) := by
  constructor
  · let R : Setoid V :=
      { r := fun x y => s x y ∨ (s x a ∧ s b y) ∨ (s x b ∧ s a y)
        iseqv :=
          { refl := fun x => Or.inl (s.refl x)
            symm := by
              rintro x y (h | ⟨h, h'⟩ | ⟨h, h'⟩)
              · exact Or.inl (s.symm h)
              · exact Or.inr (Or.inr ⟨s.symm h', s.symm h⟩)
              · exact Or.inr (Or.inl ⟨s.symm h', s.symm h⟩)
            trans := by
              rintro x y z (h | ⟨h, h'⟩ | ⟨h, h'⟩) (k | ⟨k, k'⟩ | ⟨k, k'⟩)
              · exact Or.inl (s.trans h k)
              · exact Or.inr (Or.inl ⟨s.trans h k, k'⟩)
              · exact Or.inr (Or.inr ⟨s.trans h k, k'⟩)
              · exact Or.inr (Or.inl ⟨h, s.trans h' k⟩)
              · exact Or.inr (Or.inl ⟨h, k'⟩)
              · exact Or.inl (s.trans h k')
              · exact Or.inr (Or.inr ⟨h, s.trans h' k⟩)
              · exact Or.inl (s.trans h k')
              · exact Or.inr (Or.inr ⟨h, k'⟩) } }
    have hR : s ⊔ pairS a b ≤ R :=
      sup_le (fun _ _ h => Or.inl h)
        (pairS_le.2 (Or.inr (Or.inl ⟨s.refl a, s.refl b⟩)))
    exact fun h => hR h
  · have hs : s ≤ s ⊔ pairS a b := le_sup_left
    have hab : (s ⊔ pairS a b) a b := (le_sup_right : pairS a b ≤ s ⊔ pairS a b)
      (pairS_le.1 (le_refl (pairS a b)))
    rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hs h
    · exact Setoid.trans' _ (hs h) (Setoid.trans' _ hab (hs h'))
    · exact Setoid.trans' _ (hs h) (Setoid.trans' _ (Setoid.symm' _ hab) (hs h'))

omit [DecidableEq V] in
theorem sup_pairS_eq_self {t : Setoid V} {u v : V} (h : t u v) : t ⊔ pairS u v = t :=
  sup_eq_left.2 (pairS_le.2 h)

omit [DecidableEq V] in
private theorem rel_sup_pairS (t : Setoid V) (u v : V) : (t ⊔ pairS u v) u v := by
  rw [sup_pairS_rel]
  exact Or.inr (Or.inl ⟨t.refl u, t.refl v⟩)

private theorem relabel_self (u v : V) : relabel u v u = v := by
  simp [relabel]

private theorem relabel_of_ne {u v x : V} (h : x ≠ u) : relabel u v x = x := by
  simp [relabel, h]

private theorem moveS_rel (t : Setoid V) (u v x y : V) :
    moveS t u v x y ↔ t (relabel u v x) (relabel u v y) := Iff.rfl

private theorem rel_relabel {t : Setoid V} {u v : V} (h : t u v) (x : V) :
    t x (relabel u v x) := by
  by_cases hx : x = u
  · subst hx
    rwa [relabel_self]
  · rw [relabel_of_ne hx]

theorem moveS_eq_self {t : Setoid V} {u v : V} (h : t u v) : moveS t u v = t := by
  ext x y
  rw [moveS_rel]
  exact ⟨fun k => t.trans (rel_relabel h x) (t.trans k (t.symm (rel_relabel h y))),
    fun k => t.trans (t.symm (rel_relabel h x)) (t.trans k (rel_relabel h y))⟩

omit [DecidableEq V] in
theorem comap_sup_pairS {W : Type*} (l : W → V) (s : Setoid V) (u v : W) :
    (s ⊔ pairS (l u) (l v)).comap l = s.comap l ⊔ pairS u v := by
  ext x y
  rw [Setoid.comap_rel, sup_pairS_rel, sup_pairS_rel]
  simp only [Setoid.comap_rel]

theorem moveS_sup_pairS (t : Setoid V) (u v : V) :
    moveS (t ⊔ pairS u v) u v = t ⊔ pairS u v :=
  moveS_eq_self (rel_sup_pairS t u v)

private theorem moveS_le_sup_pairS (t : Setoid V) (u v : V) : moveS t u v ≤ t ⊔ pairS u v := by
  have huv := rel_sup_pairS t u v
  intro x y h
  have ht : (t ⊔ pairS u v) (relabel u v x) (relabel u v y) :=
    (le_sup_left : t ≤ t ⊔ pairS u v) h
  exact Setoid.trans' _ (rel_relabel huv x)
    (Setoid.trans' _ ht (Setoid.symm' _ (rel_relabel huv y)))

private theorem moveS_rel_self (t : Setoid V) (u v : V) : moveS t u v u v := by
  rw [moveS_rel, relabel_self]
  by_cases h : v = u
  · subst h
    rw [relabel_self]
  · rw [relabel_of_ne h]

/-- `t ∨ uv` is `moveS t u v` with at most one further merge. -/
theorem exists_moveS_sup_pairS (t : Setoid V) (u v : V) :
    ∃ a b, moveS t u v ⊔ pairS a b = t ⊔ pairS u v := by
  by_cases hex : ∃ a, a ≠ u ∧ t a u
  · obtain ⟨a, hau, hta⟩ := hex
    refine ⟨a, u, le_antisymm ?_ ?_⟩
    · refine sup_le (moveS_le_sup_pairS t u v) (pairS_le.2 ?_)
      exact (le_sup_left : t ≤ t ⊔ pairS u v) hta
    · set M := moveS t u v ⊔ pairS a u with hM
      have hmove : moveS t u v ≤ M := le_sup_left
      have hau' : M a u := (le_sup_right : pairS a u ≤ M) (pairS_le.1 (le_refl (pairS a u)))
      refine sup_le ?_ (pairS_le.2 (hmove (moveS_rel_self t u v)))
      have key : ∀ y, y ≠ u → t a y → M u y := fun y hy h => by
        refine Setoid.trans' _ (Setoid.symm' _ hau') (hmove ?_)
        rw [moveS_rel, relabel_of_ne hau, relabel_of_ne hy]
        exact h
      intro x y hxy
      by_cases hx : x = u
      · subst hx
        by_cases hy : y = x
        · subst hy
          exact M.refl y
        · exact key y hy (t.trans hta hxy)
      · by_cases hy : y = u
        · subst hy
          exact Setoid.symm' _ (key x hx (t.trans hta (t.symm hxy)))
        · refine hmove ?_
          rw [moveS_rel, relabel_of_ne hx, relabel_of_ne hy]
          exact hxy
  · have halone : ∀ a, t a u → a = u := fun a ha => by
      by_contra hne
      exact hex ⟨a, hne, ha⟩
    have heq : moveS t u v = t ⊔ pairS u v := by
      refine le_antisymm (moveS_le_sup_pairS t u v) (sup_le ?_ (pairS_le.2 (moveS_rel_self t u v)))
      intro x y hxy
      by_cases hy : y = u
      · subst hy
        rw [halone x hxy]
      · have hx : x ≠ u := fun hx => hy (halone y (t.symm (hx ▸ hxy)))
        rw [moveS_rel, relabel_of_ne hx, relabel_of_ne hy]
        exact hxy
    refine ⟨v, v, ?_⟩
    rw [heq]
    exact sup_pairS_eq_self (Setoid.refl' _ v)

omit [DecidableEq V] in
theorem numClasses_bot [Fintype V] : numClasses (⊥ : Setoid V) = Fintype.card V := by
  have e : V ≃ Quotient (⊥ : Setoid V) :=
    Equiv.ofBijective (Quotient.mk _) ⟨fun _ _ h => Quotient.exact h, Quotient.exists_rep⟩
  rw [numClasses, ← Nat.card_congr e, Nat.card_eq_fintype_card]

omit [DecidableEq V] in
theorem numClasses_top [Nonempty V] : numClasses (⊤ : Setoid V) = 1 := by
  rw [numClasses, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ (Classical.arbitrary V)⟩⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound trivial

omit [DecidableEq V] in
theorem numClasses_pos [Finite V] [Nonempty V] (s : Setoid V) : 1 ≤ numClasses s := by
  have : Nonempty (Quotient s) := ⟨Quotient.mk s (Classical.arbitrary V)⟩
  exact Nat.card_pos

omit [DecidableEq V] in
theorem numClasses_anti [Finite V] {s t : Setoid V} (h : s ≤ t) :
    numClasses t ≤ numClasses s := by
  let f : Quotient s → Quotient t :=
    Quotient.lift (Quotient.mk t) (fun _ _ hxy => Quotient.sound (h hxy))
  have hf : Function.Surjective f := fun q => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk s x, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

omit [DecidableEq V] in
theorem subsingleton_of_numClasses_eq_one [Finite V] {s : Setoid V} (h : numClasses s = 1)
    (x y : V) : s x y := by
  rw [numClasses, Nat.card_eq_one_iff_unique] at h
  have := h.1
  exact Quotient.exact (Subsingleton.elim (Quotient.mk s x) (Quotient.mk s y))

omit [DecidableEq V] in
theorem numClasses_sup_pairS_of_not_rel [Finite V] {s : Setoid V} {u v : V} (h : ¬ s u v) :
    numClasses (s ⊔ pairS u v) + 1 = numClasses s := by
  classical
  have hle : s ≤ s ⊔ pairS u v := le_sup_left
  let f : Quotient s → Quotient (s ⊔ pairS u v) :=
    Quotient.lift (Quotient.mk _) (fun _ _ hxy => Quotient.sound (hle hxy))
  let g : {q : Quotient s // q ≠ Quotient.mk s v} → Quotient (s ⊔ pairS u v) := fun q => f q.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
      have hT : (s ⊔ pairS u v) x y := Quotient.exact hq
      rcases (sup_pairS_rel s u v x y).1 hT with hxy | ⟨_, hvy⟩ | ⟨hxv, _⟩
      · exact Subtype.ext (Quotient.sound hxy)
      · exact absurd (Quotient.sound (s.symm hvy)) h₂
      · exact absurd (Quotient.sound hxv) h₁
    · intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      by_cases hx : s x v
      · refine ⟨⟨Quotient.mk s u, fun e => h (Quotient.exact e)⟩, Quotient.sound ?_⟩
        exact (sup_pairS_rel s u v u x).2 (Or.inr (Or.inl ⟨s.refl u, s.symm hx⟩))
      · exact ⟨⟨Quotient.mk s x, fun e => hx (Quotient.exact e)⟩, rfl⟩
  calc numClasses (s ⊔ pairS u v) + 1
      = Nat.card {q : Quotient s // q ≠ Quotient.mk s v} + 1 := by
        rw [numClasses, Nat.card_congr (Equiv.ofBijective g hg)]
    _ = Nat.card (Option {q : Quotient s // q ≠ Quotient.mk s v}) := Finite.card_option.symm
    _ = numClasses s := Nat.card_congr (Equiv.optionSubtypeNe _)

omit [DecidableEq V] in
theorem numClasses_le_sup_pairS_add_one [Finite V] (s : Setoid V) (a b : V) :
    numClasses s ≤ numClasses (s ⊔ pairS a b) + 1 := by
  by_cases h : s a b
  · rw [sup_pairS_eq_self h]
    exact Nat.le_succ _
  · exact (numClasses_sup_pairS_of_not_rel h).ge

theorem numClasses_moveS_le [Finite V] (t : Setoid V) (u v : V) :
    numClasses (moveS t u v) ≤ numClasses t := by
  let f : Quotient (moveS t u v) → Quotient t :=
    Quotient.lift (fun x => Quotient.mk t (relabel u v x)) (fun _ _ hxy => Quotient.sound hxy)
  have hf : Function.Injective f := fun p q hpq => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    have hr : t (relabel u v x) (relabel u v y) := Quotient.exact hpq
    exact Quotient.sound hr
  exact Nat.card_le_card_of_injective f hf

end BlockEquilibration
