import Mathlib

/-!
# Labels joined by a random pairing

Put a label on each of `m` positions and pair the positions `(0, 1)`, `(2, 3)`, …; the last position
is idle when `m` is odd. For a set `A` of labels, `hitLabels m t A` is the set of the labels in `A`
that some pair joins to a different label. If the positions are permuted uniformly at random, then
the number of these labels is large with an exponentially small exception probability.

## Main results

* **`sum_perm_pow_hitLabels_le`**: for labels `c` of the `m` positions, a set `A` of labels in use
  and `0 ≤ x ≤ 1`, `E x ^ |hitLabels m (c ∘ σ) A| ≤ ((1 + x) / 2) ^ (|A| - 1)` for a uniformly
  random permutation `σ`.
* `exists_of_mem_hitLabels`: a label in `hitLabels m t A` is the label of an end of a pair with two
  different labels.
* `sum_perm_apply_eq`: a uniformly random permutation of `n` positions takes a given value at a
  given position with probability `1 / n`.

The bound is proved by induction on `m`, two positions at a time. Averaging over the permutations of
the positions after the first pair gives a factor `(1 + x) / 2` for the first pair, up to two
corrections: the bound is larger if the first pair uses up a label (`aloneInd`) and smaller if it
joins a label of `A` to another one (`meetInd`). Exchanging two positions shows that the second
event is at least as likely as the first (`sum_aloneInd_le`).
-/

open Finset

noncomputable section

namespace Rqc

variable {β : Type*} [DecidableEq β]

/-! ## The labels joined by a pairing -/

/-- The labels in `A` that one of the pairs `(t 0, t 1)`, `(t 2, t 3)`, … joins to a different
label. -/
def hitLabels : (m : ℕ) → (Fin m → β) → Finset β → Finset β
  | 0, _, _ => ∅
  | 1, _, _ => ∅
  | m + 2, t, A => (A.filter fun a => t 0 ≠ t 1 ∧ (a = t 0 ∨ a = t 1)) ∪
      hitLabels m (fun i => t i.succ.succ) A

theorem hitLabels_subset : ∀ (m : ℕ) (t : Fin m → β) (A : Finset β), hitLabels m t A ⊆ A
  | 0, _, A => show (∅ : Finset β) ⊆ A from empty_subset A
  | 1, _, A => show (∅ : Finset β) ⊆ A from empty_subset A
  | m + 2, _, A => union_subset (filter_subset _ _) (hitLabels_subset m _ A)

theorem hitLabels_mono : ∀ (m : ℕ) (t : Fin m → β) {A A' : Finset β}, A' ⊆ A →
    hitLabels m t A' ⊆ hitLabels m t A
  | 0, _, _, _, _ => show (∅ : Finset β) ⊆ ∅ from subset_rfl
  | 1, _, _, _, _ => show (∅ : Finset β) ⊆ ∅ from subset_rfl
  | m + 2, _, _, _, h => union_subset_union (filter_subset_filter _ h) (hitLabels_mono m _ h)

/-- A joined label is the label of an end of a pair of positions with two different labels. -/
theorem exists_of_mem_hitLabels : ∀ (m : ℕ) (t : Fin m → β) (A : Finset β) {a : β},
    a ∈ hitLabels m t A →
    ∃ (i : ℕ) (h0 : 2 * i < m) (h1 : 2 * i + 1 < m), t ⟨2 * i, h0⟩ ≠ t ⟨2 * i + 1, h1⟩ ∧
      (a = t ⟨2 * i, h0⟩ ∨ a = t ⟨2 * i + 1, h1⟩)
  | 0, _, _, a, h => absurd (show a ∈ (∅ : Finset β) from h) (notMem_empty a)
  | 1, _, _, a, h => absurd (show a ∈ (∅ : Finset β) from h) (notMem_empty a)
  | m + 2, t, A, a, h => by
    rcases mem_union.1 h with h | h
    · obtain ⟨_, h1, h2⟩ := mem_filter.1 h
      exact ⟨0, by omega, by omega, h1, h2⟩
    · obtain ⟨i, h0, h1, h2, h3⟩ := exists_of_mem_hitLabels m _ A h
      exact ⟨i + 1, by omega, by omega, h2, h3⟩

/-- The first pair and the pairs after it, when the labels are given by their values. -/
theorem hitLabels_add_two {m : ℕ} {t t' : Fin (m + 2) → β} {s : Fin m → β} (A : Finset β)
    (h0 : t' 0 = t 0)
    (h1 : t' 1 = t 1) (hs : ∀ i : Fin m, t' i.succ.succ = s i) :
    hitLabels (m + 2) t' A = (A.filter fun a => t 0 ≠ t 1 ∧ (a = t 0 ∨ a = t 1)) ∪
        hitLabels m s A := by
  obtain rfl : s = fun i : Fin m => t' i.succ.succ := funext fun i => (hs i).symm
  show (A.filter fun a => t' 0 ≠ t' 1 ∧ (a = t' 0 ∨ a = t' 1)) ∪
      hitLabels m (fun i => t' i.succ.succ) A = _
  rw [h0, h1]

omit [DecidableEq β] in
/-- A position is the first one, the second one or a later one. -/
theorem apply_eq_head_or_tail {m : ℕ} (t : Fin (m + 2) → β) (j : Fin (m + 2)) :
    t j = t 0 ∨ t j = t 1 ∨ ∃ i : Fin m, t j = t i.succ.succ := by
  by_cases h0 : j = 0
  · exact Or.inl (by rw [h0])
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h0
  by_cases h1 : j = 0
  · exact Or.inr (Or.inl (by subst h1; rfl))
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 h1
  exact Or.inr (Or.inr ⟨i, rfl⟩)

/-! ## The first pair -/

/-- The indicator of: the first pair has one label, which lies in `A` and does not occur at the
later positions. -/
def aloneInd {m : ℕ} (A : Finset β) (t : Fin (m + 2) → β) : ℝ :=
  if t 0 = t 1 ∧ t 0 ∈ A ∧ ∀ i : Fin m, t i.succ.succ ≠ t 0 then 1 else 0

/-- The indicator of: the first pair has two different labels, and at least one of them lies in `A`.
-/
def meetInd {m : ℕ} (A : Finset β) (t : Fin (m + 2) → β) : ℝ :=
  if t 0 ≠ t 1 ∧ (t 0 ∈ A ∨ t 1 ∈ A) then 1 else 0

theorem meetInd_nonneg {m : ℕ} (A : Finset β) (t : Fin (m + 2) → β) : 0 ≤ meetInd A t := by
  unfold meetInd
  split_ifs <;> norm_num

theorem aloneInd_le_one {m : ℕ} (A : Finset β) (t : Fin (m + 2) → β) : aloneInd A t ≤ 1 := by
  unfold aloneInd
  split_ifs <;> norm_num

/-- For a random order of the positions, the first pair uses up a label of `A` at most as often as
it joins a label of `A` to another one: exchange the second position with a later one. -/
theorem sum_aloneInd_le {m : ℕ} (c : Fin (m + 2) → β) {A : Finset β} (hA : A ⊆ univ.image c)
    (hk : 2 ≤ A.card) :
    ∑ π : Equiv.Perm (Fin (m + 2)), aloneInd A (c ∘ π) ≤
      ∑ π : Equiv.Perm (Fin (m + 2)), meetInd A (c ∘ π) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- without later positions the first pair cannot use up a label, because there are two labels
    refine sum_le_sum fun π _ => ?_
    have h : aloneInd A (c ∘ π) = 0 := by
      rw [aloneInd, ite_eq_right]
      rintro ⟨h01, -, -⟩
      have hsub : A ⊆ {(c ∘ π) 0} := by
        intro a ha
        obtain ⟨i, _, hi⟩ := mem_image.1 (hA ha)
        obtain ⟨j, hj⟩ := π.surjective i
        have ha' : a = (c ∘ π) j := hi.symm.trans (congrArg c hj.symm)
        rcases apply_eq_head_or_tail (c ∘ π) j with h | h | ⟨i', _⟩
        · exact mem_singleton.2 (ha'.trans h)
        · exact mem_singleton.2 (ha'.trans (h.trans h01.symm))
        · exact i'.elim0
      have h1 := card_le_card hsub
      rw [card_singleton] at h1
      omega
    rw [h]
    exact meetInd_nonneg A _
  · obtain ⟨p, p0, p1⟩ : ∃ p : Equiv.Perm (Fin (m + 2)), p 0 = 0 ∧
        p 1 = Fin.succ (Fin.succ (⟨0, hm⟩ : Fin m)) := by
      refine ⟨Equiv.swap (Fin.succ (0 : Fin (m + 1))) (Fin.succ (Fin.succ (⟨0, hm⟩ : Fin m))), ?_,
          ?_⟩
      · exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      · exact Equiv.swap_apply_left _ _
    refine le_trans (sum_le_sum fun π _ => ?_)
      (Equiv.sum_comp (Equiv.mulRight p) fun π : Equiv.Perm (Fin (m + 2)) => meetInd A (c ∘ π)).le
    show aloneInd A (c ∘ π) ≤ meetInd A (c ∘ (π * p : Equiv.Perm _))
    by_cases h : (c ∘ π) 0 = (c ∘ π) 1 ∧ (c ∘ π) 0 ∈ A ∧ ∀ i : Fin m,
        (c ∘ π) i.succ.succ ≠ (c ∘ π) 0
    · have q0 : (c ∘ (π * p : Equiv.Perm _)) 0 = (c ∘ π) 0 := by
        show c (π (p 0)) = c (π 0)
        rw [p0]
      have q1 : (c ∘ (π * p : Equiv.Perm _)) 1 =
          (c ∘ π) (Fin.succ (Fin.succ (⟨0, hm⟩ : Fin m))) := by
        show c (π (p 1)) = c (π (Fin.succ (Fin.succ (⟨0, hm⟩ : Fin m))))
        rw [p1]
      have h' : meetInd A (c ∘ (π * p : Equiv.Perm _)) = 1 := by
        rw [meetInd, ite_eq_left]
        rw [q0, q1]
        exact ⟨fun e => h.2.2 _ e.symm, Or.inl h.2.1⟩
      rw [h']
      exact aloneInd_le_one A _
    · rw [aloneInd, ite_eq_right h]
      exact meetInd_nonneg A _

/-- **The first pair**, for fixed labels `t` and a random order of the later positions, with the
bound for the later positions as hypothesis `ih`. The set `P` consists of the labels in `A` that the
first pair joins to another label. -/
theorem sum_tail_pow_hitLabels_le {m : ℕ} {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hr : r = (1 + x) / 2)
    (ih : ∀ (s : Fin m → β) (A : Finset β), A ⊆ univ.image s →
      ∑ σ : Equiv.Perm (Fin m), x ^ (hitLabels m (s ∘ σ) A).card ≤ m.factorial * r ^ (A.card - 1))
    {t : Fin (m + 2) → β} {s : Fin m → β} (hs : ∀ i : Fin m, s i = t i.succ.succ) {A P : Finset β}
    (hP : ∀ a, a ∈ P ↔ a ∈ A ∧ t 0 ≠ t 1 ∧ (a = t 0 ∨ a = t 1)) (hA : A ⊆ univ.image t) {k : ℕ}
    (hk : A.card = k + 2) :
    ∑ σ : Equiv.Perm (Fin m), x ^ (P ∪ hitLabels m (s ∘ σ) A).card ≤
      m.factorial * (r ^ k * (r + (1 - r) * aloneInd A t - (1 - r) * meetInd A t)) := by
  have hr0 : 0 ≤ r := by rw [hr]; linarith only [hx0]
  have hxr : x ≤ r := by rw [hr]; linarith only [hx1]
  have hfac : (0 : ℝ) ≤ m.factorial := Nat.cast_nonneg _
  -- the bound from a set of labels that all occur at the later positions
  have key : ∀ (A' : Finset β) (j : ℕ), A' ⊆ univ.image s →
      (∀ σ : Equiv.Perm (Fin m), j + (hitLabels m (s ∘ σ) A').card ≤
          (P ∪ hitLabels m (s ∘ σ) A).card) →
      ∑ σ : Equiv.Perm (Fin m), x ^ (P ∪ hitLabels m (s ∘ σ) A).card ≤
        x ^ j * (m.factorial * r ^ (A'.card - 1)) := by
    intro A' j hA' hj
    calc ∑ σ : Equiv.Perm (Fin m), x ^ (P ∪ hitLabels m (s ∘ σ) A).card
        ≤ ∑ σ : Equiv.Perm (Fin m), x ^ j * x ^ (hitLabels m (s ∘ σ) A').card := by
          refine sum_le_sum fun σ _ => ?_
          rw [← pow_add]
          exact pow_le_pow_of_le_one hx0 hx1 (hj σ)
      _ = x ^ j * ∑ σ : Equiv.Perm (Fin m), x ^ (hitLabels m (s ∘ σ) A').card :=
          (mul_sum _ _ _).symm
      _ ≤ x ^ j * (m.factorial * r ^ (A'.card - 1)) :=
          mul_le_mul_of_nonneg_left (ih s A' hA') (pow_nonneg hx0 j)
  have htail : ∀ a ∈ A, a = t 0 ∨ a = t 1 ∨ a ∈ univ.image s := by
    intro a ha
    obtain ⟨j, _, hj⟩ := mem_image.1 (hA ha)
    rcases apply_eq_head_or_tail t j with h | h | ⟨i, h⟩
    · exact Or.inl (hj.symm.trans h)
    · exact Or.inr (Or.inl (hj.symm.trans h))
    · exact Or.inr (Or.inr (mem_image.2 ⟨i, mem_univ _, (hs i).trans (h.symm.trans hj)⟩))
  -- the case in which all labels of `A` occur at the later positions and the first pair is not used
  have hall : (∀ a ∈ A, a ∈ univ.image s) → aloneInd A t = 0 → meetInd A t = 0 →
      ∑ σ : Equiv.Perm (Fin m), x ^ (P ∪ hitLabels m (s ∘ σ) A).card ≤
        m.factorial * (r ^ k * (r + (1 - r) * aloneInd A t - (1 - r) * meetInd A t)) := by
    intro h e1 e2
    have h' := key A 0 h fun σ => by
      rw [zero_add]
      exact card_le_card subset_union_right
    rw [pow_zero, one_mul, hk, show k + 2 - 1 = k + 1 by omega] at h'
    have e : r ^ k * (r + (1 - r) * 0 - (1 - r) * 0) = r ^ (k + 1) := by ring
    rw [e1, e2, e]
    exact h'
  by_cases h01 : t 0 = t 1
  · have e2 : meetInd A t = 0 := by
      rw [meetInd, ite_eq_right]
      exact fun h => h.1 h01
    by_cases hE : t 0 ∈ A ∧ ∀ i : Fin m, t i.succ.succ ≠ t 0
    · -- the label of the first pair is used up
      have e1 : aloneInd A t = 1 := by
        rw [aloneInd, ite_eq_left]
        exact ⟨h01, hE⟩
      have hsub : A.erase (t 0) ⊆ univ.image s := by
        intro a ha
        obtain ⟨hne, haA⟩ := mem_erase.1 ha
        rcases htail a haA with h | h | h
        · exact absurd h hne
        · exact absurd (h.trans h01.symm) hne
        · exact h
      have h' := key (A.erase (t 0)) 0 hsub fun σ => by
        rw [zero_add]
        exact card_le_card ((hitLabels_mono m (s ∘ σ) (erase_subset _ _)).trans subset_union_right)
      rw [card_erase_of_mem hE.1, hk, show k + 2 - 1 - 1 = k by omega, pow_zero, one_mul] at h'
      have e : r ^ k * (r + (1 - r) * 1 - (1 - r) * 0) = r ^ k := by ring
      rw [e1, e2, e]
      exact h'
    · have e1 : aloneInd A t = 0 := by
        rw [aloneInd, ite_eq_right]
        exact fun h => hE h.2
      have h0 : ∀ a ∈ A, a = t 0 → a ∈ univ.image s := by
        intro a ha h
        by_contra hn
        exact hE ⟨h ▸ ha, fun i hi =>
            hn (mem_image.2 ⟨i, mem_univ _, (hs i).trans (hi.trans h.symm)⟩)⟩
      refine hall (fun a ha => ?_) e1 e2
      rcases htail a ha with h | h | h
      · exact h0 a ha h
      · exact h0 a ha (h.trans h01.symm)
      · exact h
  · have e1 : aloneInd A t = 0 := by
      rw [aloneInd, ite_eq_right]
      exact fun h => h01 h.1
    by_cases hC : t 0 ∈ A ∨ t 1 ∈ A
    · -- the first pair joins one or two labels of `A`
      have e2 : meetInd A t = 1 := by
        rw [meetInd, ite_eq_left]
        exact ⟨h01, hC⟩
      have hPA : P ⊆ A := fun a ha => ((hP a).1 ha).1
      have hsub : A \ P ⊆ univ.image s := by
        intro a ha
        obtain ⟨haA, haP⟩ := mem_sdiff.1 ha
        rcases htail a haA with h | h | h
        · exact absurd ((hP a).2 ⟨haA, h01, Or.inl h⟩) haP
        · exact absurd ((hP a).2 ⟨haA, h01, Or.inr h⟩) haP
        · exact h
      have h' := key (A \ P) P.card hsub fun σ => by
        have hd : Disjoint P (hitLabels m (s ∘ σ) (A \ P)) :=
          disjoint_left.2 fun a haP ha => (mem_sdiff.1 (hitLabels_subset m _ _ ha)).2 haP
        rw [← card_union_of_disjoint hd]
        exact card_le_card (union_subset_union subset_rfl (hitLabels_mono m (s ∘ σ) sdiff_subset))
      have hP1 : 1 ≤ P.card := by
        rcases hC with h | h
        · exact card_pos.2 ⟨t 0, (hP _).2 ⟨h, h01, Or.inl rfl⟩⟩
        · exact card_pos.2 ⟨t 1, (hP _).2 ⟨h, h01, Or.inr rfl⟩⟩
      have hP2 : P.card ≤ 2 := by
        have h : P ⊆ {t 0, t 1} := fun a ha =>
            mem_insert.2 (((hP a).1 ha).2.2.imp id mem_singleton.2)
        exact (card_le_card h).trans card_le_two
      have haux : ∀ l : ℕ, x * r ^ (l - 1) ≤ r ^ l := by
        intro l
        cases l with
        | zero => simpa using hx1
        | succ l =>
          calc x * r ^ (l + 1 - 1) = r ^ l * x := by rw [Nat.add_sub_cancel, mul_comm]
            _ ≤ r ^ l * r := mul_le_mul_of_nonneg_left hxr (pow_nonneg hr0 l)
            _ = r ^ (l + 1) := (pow_succ r l).symm
      have hval : x ^ P.card * r ^ ((A \ P).card - 1) ≤ r ^ k * x := by
        rw [card_sdiff_of_subset hPA, hk]
        obtain hj | hj : P.card = 1 ∨ P.card = 2 := by omega
        · rw [hj, pow_one, show k + 2 - 1 - 1 = k by omega]
          exact (mul_comm _ _).le
        · rw [hj, show k + 2 - 2 - 1 = k - 1 by omega]
          calc x ^ 2 * r ^ (k - 1) = x * (x * r ^ (k - 1)) := by ring
            _ ≤ x * r ^ k := mul_le_mul_of_nonneg_left (haux k) hx0
            _ = r ^ k * x := mul_comm _ _
      have e : r ^ k * (r + (1 - r) * 0 - (1 - r) * 1) = r ^ k * x := by
        have : r + (1 - r) * 0 - (1 - r) * 1 = x := by rw [hr]; ring
        rw [this]
      rw [e1, e2, e]
      calc ∑ σ : Equiv.Perm (Fin m), x ^ (P ∪ hitLabels m (s ∘ σ) A).card
          ≤ x ^ P.card * (m.factorial * r ^ ((A \ P).card - 1)) := h'
        _ = m.factorial * (x ^ P.card * r ^ ((A \ P).card - 1)) := by ring
        _ ≤ m.factorial * (r ^ k * x) := mul_le_mul_of_nonneg_left hval hfac
    · -- the first pair has no label of `A`
      have e2 : meetInd A t = 0 := by
        rw [meetInd, ite_eq_right]
        exact fun h => hC h.2
      refine hall (fun a ha => ?_) e1 e2
      rcases htail a ha with h | h | h
      · exact (hC (Or.inl (h ▸ ha))).elim
      · exact (hC (Or.inr (h ▸ ha))).elim
      · exact h

/-! ## The average over all orders -/

/-- The permutations of the positions after the first pair. -/
theorem exists_tailPerm (m : ℕ) : ∃ ext : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2)),
    (∀ ρ, ext ρ 0 = 0) ∧ (∀ ρ, ext ρ 1 = 1) ∧ ∀ ρ i, ext ρ i.succ.succ = (ρ i).succ.succ := by
  let ext : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2)) := fun ρ =>
    Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, ρ))
  have e0 : ∀ ρ, ext ρ 0 = 0 := fun ρ => by simp [ext]
  have e1 : ∀ ρ, ext ρ 1 = 1 := fun ρ => by
    show ext ρ (Fin.succ 0) = 1
    simp [ext]
  have e2 : ∀ ρ i, ext ρ i.succ.succ = (ρ i).succ.succ := fun ρ i => by simp [ext]
  exact ⟨ext, e0, e1, e2⟩

/-- A sum over all orders, averaged over further permutations of the later positions. -/
theorem factorial_mul_sum_perm {m m' : ℕ} (F : Equiv.Perm (Fin m') → ℝ)
    (ext : Equiv.Perm (Fin m) → Equiv.Perm (Fin m')) :
    (m.factorial : ℝ) * ∑ π, F π = ∑ π, ∑ ρ, F (π * ext ρ) := by
  rw [sum_comm]
  have h : ∀ ρ, ∑ π, F (π * ext ρ) = ∑ π, F π := fun ρ => Equiv.sum_comp (Equiv.mulRight (ext ρ)) F
  simp only [h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The trivial case of the bound: at most one label. -/
theorem sum_perm_pow_le_factorial {m : ℕ} {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (f : Equiv.Perm (Fin m) → ℕ) {l : ℕ} (hl : l ≤ 1) :
    ∑ σ : Equiv.Perm (Fin m), x ^ f σ ≤ m.factorial * r ^ (l - 1) := by
  rw [show l - 1 = 0 by omega, pow_zero, mul_one]
  calc ∑ σ : Equiv.Perm (Fin m), x ^ f σ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℝ) :=
        sum_le_sum fun σ _ => pow_le_one₀ hx0 hx1
    _ = m.factorial := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **The number of labels joined by a random pairing.** Let `c` be labels of `m` positions and `A`
a set of labels in use. For a uniformly random order of the positions, let `G` be the number of
labels in `A` that some pair joins to a different label. Then `E x ^ G ≤ ((1 + x) / 2) ^ (|A| - 1)`
for `0 ≤ x ≤ 1`. -/
theorem sum_perm_pow_hitLabels_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ (m : ℕ) (c : Fin m → β)
    (A : Finset β),
    A ⊆ univ.image c →
    ∑ σ : Equiv.Perm (Fin m), x ^ (hitLabels m (c ∘ σ) A).card ≤
        m.factorial * ((1 + x) / 2) ^ (A.card - 1)
  | 0, _, _, hA => sum_perm_pow_le_factorial hx0 hx1 _
      ((card_le_card hA).trans (card_image_le.trans (by simp)))
  | 1, _, _, hA => sum_perm_pow_le_factorial hx0 hx1 _
      ((card_le_card hA).trans (card_image_le.trans (by simp)))
  | m + 2, c, A, hA => by
    by_cases hk1 : A.card ≤ 1
    · exact sum_perm_pow_le_factorial hx0 hx1 _ hk1
    obtain ⟨k, hk⟩ : ∃ k, A.card = k + 2 := ⟨A.card - 2, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + x) / 2 := ⟨_, rfl⟩
    have ih : ∀ (s : Fin m → β) (A : Finset β), A ⊆ univ.image s →
        ∑ σ : Equiv.Perm (Fin m), x ^ (hitLabels m (s ∘ σ) A).card ≤
            m.factorial * r ^ (A.card - 1) := by
      intro s A' hA'
      rw [hr]
      exact sum_perm_pow_hitLabels_le hx0 hx1 m s A' hA'
    have hr0 : 0 ≤ r := by rw [hr]; linarith only [hx0]
    have hr1 : r ≤ 1 := by rw [hr]; linarith only [hx1]
    have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    obtain ⟨ext, e0, e1, e2⟩ := exists_tailPerm m
    -- the average over the orders of the later positions
    have h2 : ∀ π : Equiv.Perm (Fin (m + 2)),
        ∑ ρ : Equiv.Perm (Fin m), x ^ (hitLabels (m + 2) (c ∘ (π * ext ρ : Equiv.Perm _)) A).card ≤
          m.factorial *
              (r ^ k * (r + (1 - r) * aloneInd A (c ∘ π) - (1 - r) * meetInd A (c ∘ π))) := by
      intro π
      have hAπ : A ⊆ univ.image (c ∘ π) := by
        intro a ha
        obtain ⟨i, _, hi⟩ := mem_image.1 (hA ha)
        obtain ⟨j, hj⟩ := π.surjective i
        exact mem_image.2 ⟨j, mem_univ _, (congrArg c hj).trans hi⟩
      have h3 := sum_tail_pow_hitLabels_le (t := c ∘ π) (s := fun i => (c ∘ π) i.succ.succ)
        (P := A.filter fun a => (c ∘ π) 0 ≠ (c ∘ π) 1 ∧
            (a = (c ∘ π) 0 ∨ a = (c ∘ π) 1)) hx0 hx1 hr ih (fun _ => rfl)
        (fun _ => mem_filter) hAπ hk
      refine le_trans (le_of_eq (sum_congr rfl fun ρ _ => ?_)) h3
      rw [hitLabels_add_two (t := c ∘ π) (s := (fun i => (c ∘ π) i.succ.succ) ∘ ρ) A]
      · show c (π (ext ρ 0)) = c (π 0)
        rw [e0]
      · show c (π (ext ρ 1)) = c (π 1)
        rw [e1]
      · intro i
        show c (π (ext ρ i.succ.succ)) = c (π (ρ i).succ.succ)
        rw [e2]
    have h4 := (factorial_mul_sum_perm
      (fun π : Equiv.Perm (Fin (m + 2)) => x ^ (hitLabels (m + 2) (c ∘ π) A).card) ext).le.trans
      (sum_le_sum fun π _ => h2 π)
    have h5 : ∑ π : Equiv.Perm (Fin (m + 2)),
        (m.factorial : ℝ) *
            (r ^ k * (r + (1 - r) * aloneInd A (c ∘ π) - (1 - r) * meetInd A (c ∘ π))) =
        m.factorial * (r ^ k * ((m + 2).factorial * r +
            (1 - r) * (∑ π : Equiv.Perm (Fin (m + 2)), aloneInd A (c ∘ π) -
          ∑ π : Equiv.Perm (Fin (m + 2)), meetInd A (c ∘ π)))) := by
      rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
          card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h6 := sum_aloneInd_le c hA (by omega)
    have h7 : (m.factorial : ℝ) * ∑ π : Equiv.Perm (Fin (m + 2)),
        x ^ (hitLabels (m + 2) (c ∘ π) A).card ≤
        m.factorial * ((m + 2).factorial * r ^ (k + 1)) := by
      refine (h4.trans h5.le).trans (mul_le_mul_of_nonneg_left ?_ hfac.le)
      have h8 := mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 h6)
      have h9 : ((m + 2).factorial : ℝ) * r +
          (1 - r) * (∑ π : Equiv.Perm (Fin (m + 2)), aloneInd A (c ∘ π) -
          ∑ π : Equiv.Perm (Fin (m + 2)), meetInd A (c ∘ π)) ≤ (m + 2).factorial * r := by
        linarith only [h8]
      calc _ ≤ r ^ k * ((m + 2).factorial * r) := mul_le_mul_of_nonneg_left h9 (pow_nonneg hr0 k)
        _ = (m + 2).factorial * r ^ (k + 1) := by ring
    rw [← hr, hk, show k + 2 - 1 = k + 1 by omega]
    exact le_of_mul_le_mul_left h7 hfac

/-! ## One position of a random order -/

/-- A uniformly random permutation takes the value `x` at the position `i` with probability `1 / n`.
-/
theorem sum_perm_apply_eq {n : ℕ} (i x : Fin n) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), (if σ i = x then (1 : ℝ) else 0) = n.factorial := by
  have h : ∀ y : Fin n, ∑ σ : Equiv.Perm (Fin n), (if σ i = y then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin n), if σ i = x then (1 : ℝ) else 0 := by
    intro y
    refine (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap x y))
      fun σ : Equiv.Perm (Fin n) => if σ i = y then (1 : ℝ) else 0).symm.trans
          (sum_congr rfl fun σ _ => ?_)
    have e : Equiv.swap x y (σ i) = y ↔ σ i = x :=
      ⟨fun h => (Equiv.swap x y).injective (h.trans (Equiv.swap_apply_left x y).symm),
        fun h => by rw [h, Equiv.swap_apply_left]⟩
    show (if Equiv.swap x y (σ i) = y then (1 : ℝ) else 0) = if σ i = x then (1 : ℝ) else 0
    by_cases h : σ i = x
    · rw [ite_eq_left (e.2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (e.1 h'), ite_eq_right h]
  have h1 : ∑ y : Fin n, ∑ σ : Equiv.Perm (Fin n), (if σ i = y then (1 : ℝ) else 0) =
      n * ∑ σ : Equiv.Perm (Fin n), if σ i = x then (1 : ℝ) else 0 :=
    (sum_congr rfl fun y _ => h y).trans
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← h1, sum_comm]
  calc ∑ σ : Equiv.Perm (Fin n), ∑ y : Fin n, (if σ i = y then (1 : ℝ) else 0) =
        ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) := sum_congr rfl fun σ _ => by simp
    _ = n.factorial := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]

end Rqc

end
