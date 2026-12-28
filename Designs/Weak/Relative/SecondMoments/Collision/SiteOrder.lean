import Designs.Weak.Relative.SecondMoments.Collision.Cone

/-!
# An order of the sites adapted to a connected word

`exists_order`: for every word whose gates connect all sites there is an order `F` of the sites such that the action of
the word on coefficients satisfies `StepBound` with the factor `(2 u y)^⌈m/2⌉`. `setAct_transient_le`: a connected word
costs every transient set a factor `2u`.

The order is read off from a permutation `σ` of the sites, built by induction on the word (`exists_perm`). The cycles of
`σ` are cyclic lists of the sites of the components of the word, and `changes σ A` counts the sites `x` for which the
membership in `A` differs at `x` and `σ x`. A gate on sites `i`, `j` in different cycles joins the two cycles at `i` and
`j` (`exists_merge`); this does not change the count for sets that contain both or none of `i`, `j`. A conflict changes
the membership of one site, hence the count by at most `2` (`changes_le_add_two`). So a walk that starts at `A` has at
least `changes σ A / 2` conflicts. For a connected word `σ` has a single cycle, and `F` runs once around it.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

namespace SiteOrder

/-! ## Orbits of a permutation of the sites -/

/-- Some iterate of `σ` sends `a` to `b`. -/
def Reach (σ : Equiv.Perm (Fin n)) (a b : Fin n) : Prop := ∃ k : ℕ, (⇑σ)^[k] a = b

theorem Reach.refl (σ : Equiv.Perm (Fin n)) (a : Fin n) : Reach σ a a := ⟨0, rfl⟩

theorem Reach.step (σ : Equiv.Perm (Fin n)) (a : Fin n) : Reach σ a (σ a) := ⟨1, rfl⟩

theorem Reach.trans {σ : Equiv.Perm (Fin n)} {a b c : Fin n} (h : Reach σ a b) (h' : Reach σ b c) : Reach σ a c := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

/-- Two equal iterates give a period. -/
theorem iterate_sub_eq (σ : Equiv.Perm (Fin n)) (x : Fin n) {a b : ℕ} (hab : a < b)
    (h : (⇑σ)^[a] x = (⇑σ)^[b] x) : (⇑σ)^[b - a] x = x := by
  have h0 : a + (b - a) = b := by omega
  have h1 : (⇑σ)^[a] ((⇑σ)^[b - a] x) = (⇑σ)^[a] x := by
    rw [← Function.iterate_add_apply (⇑σ) a (b - a) x, h0]
    exact h.symm
  exact Function.Injective.iterate σ.injective a h1

theorem exists_period (σ : Equiv.Perm (Fin n)) (x : Fin n) : ∃ p : ℕ, 0 < p ∧ (⇑σ)^[p] x = x := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⇑σ)^[k] x)
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact ⟨b - a, by omega, iterate_sub_eq σ x h1 h⟩
  · exact ⟨a - b, by omega, iterate_sub_eq σ x h1 h.symm⟩

theorem iterate_mul_period {σ : Equiv.Perm (Fin n)} {x : Fin n} {p : ℕ} (h : (⇑σ)^[p] x = x) (m : ℕ) :
    (⇑σ)^[p * m] x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 : p * (m + 1) = p * m + p := by ring
    rw [h0, Function.iterate_add_apply, h, ih]

theorem Reach.symm {σ : Equiv.Perm (Fin n)} {a b : Fin n} (h : Reach σ a b) : Reach σ b a := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨p, hp, hpa⟩ := exists_period σ a
  have hle : k ≤ p * k := by
    calc k = 1 * k := (one_mul k).symm
      _ ≤ p * k := Nat.mul_le_mul_right k hp
  have h0 : p * k - k + k = p * k := by omega
  refine ⟨p * k - k, ?_⟩
  rw [← hk, ← Function.iterate_add_apply (⇑σ) (p * k - k) k a, h0]
  exact iterate_mul_period hpa k

/-- If every step of `σ` can be made by `τ`, every orbit of `σ` lies in an orbit of `τ`. -/
theorem reach_of_step {σ τ : Equiv.Perm (Fin n)} (h : ∀ x, Reach τ x (σ x)) {a b : Fin n} (hab : Reach σ a b) :
    Reach τ a b := by
  obtain ⟨k, hk⟩ := hab
  have key : ∀ l : ℕ, Reach τ a ((⇑σ)^[l] a) := by
    intro l
    induction l with
    | zero => exact Reach.refl τ a
    | succ l ih =>
      have hs : (⇑σ)^[l + 1] a = σ ((⇑σ)^[l] a) := Function.iterate_succ_apply' (⇑σ) l a
      rw [hs]
      exact ih.trans (h _)
  have hk' := key k
  rw [hk] at hk'
  exact hk'

/-! ## The number of colour changes around the cycles -/

/-- The number of sites `x` such that `B` separates `x` and `σ x`. -/
def changes (σ : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : ℕ :=
  (univ.filter fun x : Fin n => ¬(x ∈ B ↔ σ x ∈ B)).card

/-- Joining the orbits of `i` and `j` does not increase the number of changes of a set that contains both or none. -/
theorem exists_merge (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ∃ τ : Equiv.Perm (Fin n), Reach τ i j ∧ (∀ a b, Reach σ a b → Reach τ a b) ∧
      ∀ B : Finset (Fin n), (i ∈ B ↔ j ∈ B) → changes τ B ≤ changes σ B := by
  by_cases h : Reach σ i j
  · exact ⟨σ, h, fun _ _ hab => hab, fun _ _ => le_rfl⟩
  obtain ⟨τ, hi, hj, ho⟩ : ∃ τ : Equiv.Perm (Fin n), τ i = σ j ∧ τ j = σ i ∧
      ∀ x, x ≠ i → x ≠ j → τ x = σ x := by
    refine ⟨σ * Equiv.swap i j, ?_, ?_, fun x hxi hxj => ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have key : ∀ k : ℕ, Reach τ i j ∨ Reach τ i ((⇑σ)^[k + 1] j) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨1, hi⟩
    | succ k ih =>
      rcases ih with ih | ih
      · exact Or.inl ih
      · by_cases hx : (⇑σ)^[k + 1] j = j
        · rw [hx] at ih
          exact Or.inl ih
        · have hxi : (⇑σ)^[k + 1] j ≠ i := fun h' => h (Reach.symm ⟨k + 1, h'⟩)
          have hs : (⇑σ)^[k + 1 + 1] j = σ ((⇑σ)^[k + 1] j) := Function.iterate_succ_apply' (⇑σ) (k + 1) j
          have hs' : (⇑σ)^[k + 1 + 1] j = τ ((⇑σ)^[k + 1] j) := hs.trans (ho _ hxi hx).symm
          rw [hs']
          exact Or.inr (ih.trans (Reach.step τ _))
  have hτ : Reach τ i j := by
    obtain ⟨p, hp, hpj⟩ := exists_period σ j
    have hp1 : p - 1 + 1 = p := by omega
    rcases key (p - 1) with h1 | h1
    · exact h1
    · rw [hp1, hpj] at h1
      exact h1
  have hstep : ∀ x, Reach τ x (σ x) := by
    intro x
    by_cases hxi : x = i
    · have h1 : Reach τ i (τ j) := hτ.trans (Reach.step τ j)
      rw [hj] at h1
      rw [hxi]
      exact h1
    · by_cases hxj : x = j
      · have h1 : Reach τ j (τ i) := hτ.symm.trans (Reach.step τ i)
        rw [hi] at h1
        rw [hxj]
        exact h1
      · have h1 : Reach τ x (τ x) := Reach.step τ x
        rw [ho x hxi hxj] at h1
        exact h1
  refine ⟨τ, hτ, fun a b hab => reach_of_step hstep hab, fun B hB => ?_⟩
  have hsub : (univ.filter fun x : Fin n => ¬(x ∈ B ↔ τ x ∈ B)) ⊆
      (univ.filter fun x : Fin n => ¬(x ∈ B ↔ σ x ∈ B)).image (Equiv.swap i j) := by
    intro x hx
    have hx' : ¬(x ∈ B ↔ τ x ∈ B) := (mem_filter.1 hx).2
    refine mem_image.2 ?_
    by_cases hxi : x = i
    · have h1 : ¬(j ∈ B ↔ σ j ∈ B) := by
        intro h'
        apply hx'
        rw [hxi, hi]
        exact hB.trans h'
      exact ⟨j, mem_filter.2 ⟨mem_univ j, h1⟩, (Equiv.swap_apply_right i j).trans hxi.symm⟩
    · by_cases hxj : x = j
      · have h1 : ¬(i ∈ B ↔ σ i ∈ B) := by
          intro h'
          apply hx'
          rw [hxj, hj]
          exact hB.symm.trans h'
        exact ⟨i, mem_filter.2 ⟨mem_univ i, h1⟩, (Equiv.swap_apply_left i j).trans hxj.symm⟩
      · have h1 : ¬(x ∈ B ↔ σ x ∈ B) := by
          intro h'
          apply hx'
          rw [ho x hxi hxj]
          exact h'
        exact ⟨x, mem_filter.2 ⟨mem_univ x, h1⟩, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
  exact (card_le_card hsub).trans card_image_le

/-- Changing the membership of one site changes the count by at most `2`. -/
theorem changes_le_add_two (σ : Equiv.Perm (Fin n)) {A B : Finset (Fin n)} (z : Fin n)
    (h : ∀ x, x ≠ z → (x ∈ B ↔ x ∈ A)) : changes σ A ≤ changes σ B + 2 := by
  have hsub : (univ.filter fun x : Fin n => ¬(x ∈ A ↔ σ x ∈ A)) ⊆
      insert z (insert (σ.symm z) (univ.filter fun x : Fin n => ¬(x ∈ B ↔ σ x ∈ B))) := by
    intro x hx
    have hx' : ¬(x ∈ A ↔ σ x ∈ A) := (mem_filter.1 hx).2
    by_cases hxz : x = z
    · exact mem_insert.2 (Or.inl hxz)
    · refine mem_insert.2 (Or.inr ?_)
      by_cases hs : σ x = z
      · have h1 : x = σ.symm z := by rw [← hs, Equiv.symm_apply_apply]
        exact mem_insert.2 (Or.inl h1)
      · have h1 : ¬(x ∈ B ↔ σ x ∈ B) := fun h' => hx' (((h x hxz).symm.trans h').trans (h (σ x) hs))
        exact mem_insert.2 (Or.inr (mem_filter.2 ⟨mem_univ x, h1⟩))
  have h0 : changes σ A ≤
      (insert z (insert (σ.symm z) (univ.filter fun x : Fin n => ¬(x ∈ B ↔ σ x ∈ B)))).card := card_le_card hsub
  have h1 : (insert (σ.symm z) (univ.filter fun x : Fin n => ¬(x ∈ B ↔ σ x ∈ B))).card ≤ changes σ B + 1 :=
    card_insert_le _ _
  exact (h0.trans (card_insert_le _ _)).trans (Nat.add_le_add_right h1 1)

/-- If `σ` has a single cycle, every transient set has a change. -/
theorem one_le_changes {σ : Equiv.Perm (Fin n)} (hσ : ∀ a b, Reach σ a b) {A : Finset (Fin n)} (hA : Transient A) :
    1 ≤ changes σ A := by
  obtain ⟨hA1, hA2⟩ := hA
  by_contra hlt
  have h0 : changes σ A = 0 := by omega
  have h1 : (univ.filter fun x : Fin n => ¬(x ∈ A ↔ σ x ∈ A)) = ∅ := card_eq_zero.1 h0
  have hs : ∀ x, x ∈ A ↔ σ x ∈ A := by
    intro x
    by_contra hx
    have h2 : x ∈ univ.filter fun x : Fin n => ¬(x ∈ A ↔ σ x ∈ A) := mem_filter.2 ⟨mem_univ x, hx⟩
    rw [h1] at h2
    exact notMem_empty x h2
  have hr : ∀ (a : Fin n) (k : ℕ), a ∈ A ↔ (⇑σ)^[k] a ∈ A := by
    intro a k
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      have h2 : (⇑σ)^[k + 1] a = σ ((⇑σ)^[k] a) := Function.iterate_succ_apply' (⇑σ) k a
      rw [h2]
      exact ih.trans (hs _)
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hA1
  refine hA2 (eq_univ_iff_forall.2 fun b => ?_)
  obtain ⟨k, hk⟩ := hσ a b
  have h2 := (hr a k).1 ha
  rw [hk] at h2
  exact h2

/-! ## The list of an orbit -/

/-- `x, σ x, σ² x, …`, `k` entries. -/
def orbitList (σ : Equiv.Perm (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, x => x :: orbitList σ k (σ x)

theorem orbitList_zero (σ : Equiv.Perm (Fin n)) (x : Fin n) : orbitList σ 0 x = [] := rfl

theorem orbitList_succ (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    orbitList σ (k + 1) x = x :: orbitList σ k (σ x) := rfl

theorem mem_orbitList (σ : Equiv.Perm (Fin n)) (y : Fin n) (k : ℕ) :
    ∀ x : Fin n, y ∈ orbitList σ k x ↔ ∃ l : ℕ, l < k ∧ (⇑σ)^[l] x = y := by
  induction k with
  | zero =>
    intro x
    constructor
    · intro h
      rw [orbitList_zero] at h
      simp at h
    · rintro ⟨l, hl, -⟩
      exact absurd hl (Nat.not_lt_zero l)
  | succ k ih =>
    intro x
    rw [orbitList_succ, List.mem_cons]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨0, Nat.succ_pos k, h.symm⟩
      · obtain ⟨l, hl, hy⟩ := (ih (σ x)).1 h
        exact ⟨l + 1, Nat.succ_lt_succ hl, hy⟩
    · rintro ⟨l, hl, hy⟩
      rcases l with _ | l
      · exact Or.inl hy.symm
      · exact Or.inr ((ih (σ x)).2 ⟨l, Nat.lt_of_succ_lt_succ hl, hy⟩)

theorem nodup_orbitList (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ∀ x : Fin n, (∀ a b : ℕ, a < b → b < k → (⇑σ)^[a] x ≠ (⇑σ)^[b] x) → (orbitList σ k x).Nodup := by
  induction k with
  | zero => exact fun _ _ => List.nodup_nil
  | succ k ih =>
    intro x h
    rw [orbitList_succ, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨l, hl, hy⟩ := (mem_orbitList σ x k (σ x)).1 hm
      exact h 0 (l + 1) (Nat.succ_pos l) (Nat.succ_lt_succ hl) hy.symm
    · refine ih (σ x) fun a b hab hb heq => ?_
      exact h (a + 1) (b + 1) (Nat.succ_lt_succ hab) (Nat.succ_lt_succ hb) heq

/-- The cuts along an orbit occur at entries `y` such that `A` separates `y` and `σ y`. -/
theorem cuts_orbitList_le (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (k : ℕ) :
    ∀ x : Fin n, cuts (orbitList σ k x) A ≤
      ((orbitList σ k x).filter fun y => decide (¬(y ∈ A ↔ σ y ∈ A))).length := by
  induction k with
  | zero =>
    intro x
    have h : cuts (orbitList σ 0 x) A = 0 := rfl
    exact h.le.trans (Nat.zero_le _)
  | succ k ih =>
    intro x
    rcases k with _ | k
    · have h : cuts (orbitList σ (0 + 1) x) A = 0 := rfl
      exact h.le.trans (Nat.zero_le _)
    · have h3 : cuts (orbitList σ (k + 1 + 1) x) A =
          (if x ∈ A ↔ σ x ∈ A then 0 else 1) + cuts (orbitList σ (k + 1) (σ x)) A := rfl
      have hih := ih (σ x)
      by_cases hx : x ∈ A ↔ σ x ∈ A
      · have h4 : ((x :: orbitList σ (k + 1) (σ x)).filter fun y => decide (¬(y ∈ A ↔ σ y ∈ A))) =
            (orbitList σ (k + 1) (σ x)).filter fun y => decide (¬(y ∈ A ↔ σ y ∈ A)) :=
          List.filter_cons_of_neg (fun h => (of_decide_eq_true h : ¬(x ∈ A ↔ σ x ∈ A)) hx)
        rw [h3, orbitList_succ σ (k + 1) x, h4, ite_eq_left hx, Nat.zero_add]
        exact hih
      · have h4 : ((x :: orbitList σ (k + 1) (σ x)).filter fun y => decide (¬(y ∈ A ↔ σ y ∈ A))) =
            x :: (orbitList σ (k + 1) (σ x)).filter fun y => decide (¬(y ∈ A ↔ σ y ∈ A)) :=
          List.filter_cons_of_pos (decide_eq_true hx)
        rw [h3, orbitList_succ σ (k + 1) x, h4, ite_eq_right hx, List.length_cons]
        exact (Nat.add_comm 1 _).le.trans (Nat.add_le_add_right hih 1)

/-- A permutation with a single cycle gives an order of the sites with at most `changes σ A` cuts. -/
theorem exists_orbit_order (σ : Equiv.Perm (Fin n)) (x : Fin n) (hσ : ∀ y, Reach σ x y) :
    ∃ F : List (Fin n), IsOrder F ∧ ∀ A : Finset (Fin n), cuts F A ≤ changes σ A := by
  have hex : ∃ p : ℕ, 0 < p ∧ (⇑σ)^[p] x = x := exists_period σ x
  obtain ⟨p, ⟨hp, hpx⟩, hmin⟩ : ∃ p : ℕ, (0 < p ∧ (⇑σ)^[p] x = x) ∧
      ∀ m : ℕ, m < p → ¬(0 < m ∧ (⇑σ)^[m] x = x) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hnd : (orbitList σ p x).Nodup := by
    refine nodup_orbitList σ p x fun a b hab hb heq => ?_
    exact hmin (b - a) (by omega) ⟨by omega, iterate_sub_eq σ x hab heq⟩
  refine ⟨orbitList σ p x, ⟨hnd, fun y => ?_⟩, fun A => ?_⟩
  · obtain ⟨k, hk⟩ := hσ y
    have h1 : (⇑σ)^[k % p + p * (k / p)] x = y := by
      rw [Nat.mod_add_div]
      exact hk
    rw [Function.iterate_add_apply, iterate_mul_period hpx] at h1
    exact (mem_orbitList σ y p x).2 ⟨k % p, Nat.mod_lt k hp, h1⟩
  · refine (cuts_orbitList_le σ A p x).trans ?_
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    show _ ≤ (univ.filter fun y : Fin n => ¬(y ∈ A ↔ σ y ∈ A)).card
    refine card_le_card fun y hy => ?_
    have h1 := (List.mem_filter.1 (List.mem_toFinset.1 hy)).2
    exact mem_filter.2 ⟨mem_univ y, (of_decide_eq_true h1 : ¬(y ∈ A ↔ σ y ∈ A))⟩

/-- If the ends of every gate of a connected word lie in one orbit, there is a single orbit. -/
theorem reach_of_connected {σ : Equiv.Perm (Fin n)} {W : List (Gate n)} (hW : (gateGraph W).Connected)
    (hσ : ∀ e ∈ W, Reach σ e.fst e.snd) (x y : Fin n) : Reach σ x y := by
  have adj : ∀ a b, (gateGraph W).Adj a b → Reach σ a b := by
    intro a b hab
    rw [gateGraph, SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨⟨g, hg, hz⟩, _⟩ := hab
    have h1 : Reach σ g.fst g.snd := hσ g hg
    rcases Sym2.eq_iff.mp hz with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact h1
    · rw [ha, hb]
      exact h1.symm
  obtain ⟨p⟩ := hW.preconnected x y
  induction p with
  | nil => exact Reach.refl σ _
  | cons hadj _ ih => exact (adj _ _ hadj).trans ih

/-! ## One gate -/

theorem moveRate_pos' (hq : 1 < q) : 0 < moveRate q := by
  have hq0 : 0 < q := by linarith
  have h1 : 0 < q ^ 2 + 1 := by positivity
  unfold moveRate
  exact div_pos hq0 h1

theorem two_moveRate_le_one (q : ℝ) : 2 * moveRate q ≤ 1 := by
  have h1 : 0 < q ^ 2 + 1 := by positivity
  have h2 : 2 * moveRate q = 2 * q / (q ^ 2 + 1) := by
    unfold moveRate
    ring
  rw [h2, div_le_one h1]
  nlinarith [sq_nonneg (q - 1)]

/-- Adding both sites of a conflict changes the membership of one site. -/
theorem exists_insert_diff {A : Finset (Fin n)} {i j : Fin n} (h : ¬(i ∈ A ↔ j ∈ A)) :
    ∃ z, ∀ x, x ≠ z → (x ∈ insert i (insert j A) ↔ x ∈ A) := by
  by_cases hi : i ∈ A
  · refine ⟨j, fun x hx => ⟨fun hm => ?_, fun hm => mem_insert_of_mem (mem_insert_of_mem hm)⟩⟩
    rcases mem_insert.1 hm with h1 | h1
    · rw [h1]
      exact hi
    · rcases mem_insert.1 h1 with h2 | h2
      · exact absurd h2 hx
      · exact h2
  · have hj : j ∈ A := by
      by_contra hj
      exact h (iff_of_false hi hj)
    refine ⟨i, fun x hx => ⟨fun hm => ?_, fun hm => mem_insert_of_mem (mem_insert_of_mem hm)⟩⟩
    rcases mem_insert.1 hm with h1 | h1
    · exact absurd h1 hx
    · rcases mem_insert.1 h1 with h2 | h2
      · rw [h2]
        exact hj
      · exact h2

/-- Removing both sites of a conflict changes the membership of one site. -/
theorem exists_erase_diff {A : Finset (Fin n)} {i j : Fin n} (h : ¬(i ∈ A ↔ j ∈ A)) :
    ∃ z, ∀ x, x ≠ z → (x ∈ (A.erase i).erase j ↔ x ∈ A) := by
  by_cases hi : i ∈ A
  · have hj : j ∉ A := fun hj => h (iff_of_true hi hj)
    refine ⟨i, fun x hx => ⟨fun hm => (mem_erase.1 (mem_erase.1 hm).2).2, fun hm => ?_⟩⟩
    have hxj : x ≠ j := by
      intro h1
      rw [h1] at hm
      exact hj hm
    exact mem_erase.2 ⟨hxj, mem_erase.2 ⟨hx, hm⟩⟩
  · refine ⟨j, fun x hx => ⟨fun hm => (mem_erase.1 (mem_erase.1 hm).2).2, fun hm => ?_⟩⟩
    have hxi : x ≠ i := by
      intro h1
      rw [h1] at hm
      exact hi hm
    exact mem_erase.2 ⟨hx, mem_erase.2 ⟨hxi, hm⟩⟩

theorem insert_agree (A : Finset (Fin n)) (i j : Fin n) :
    i ∈ insert i (insert j A) ↔ j ∈ insert i (insert j A) :=
  iff_of_true (mem_insert_self i _) (mem_insert_of_mem (mem_insert_self j A))

theorem erase_agree (A : Finset (Fin n)) (i j : Fin n) :
    i ∈ (A.erase i).erase j ↔ j ∈ (A.erase i).erase j :=
  iff_of_false (fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl) (fun h => (mem_erase.1 h).1 rfl)

/-- Changing the membership of one site changes the distance to `E` by at most one. -/
theorem card_symmDiff_le_add_one (E : Finset (Fin n)) {A B : Finset (Fin n)} (z : Fin n)
    (h : ∀ x, x ≠ z → (x ∈ B ↔ x ∈ A)) : (symmDiff E B).card ≤ (symmDiff E A).card + 1 := by
  have hsub : symmDiff E B ⊆ insert z (symmDiff E A) := by
    intro x hx
    by_cases hxz : x = z
    · exact mem_insert.2 (Or.inl hxz)
    · refine mem_insert.2 (Or.inr ?_)
      rw [mem_symmDiff] at hx ⊢
      rw [h x hxz] at hx
      exact hx
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- The arithmetic of one outcome of a conflict. -/
theorem half_step {u y P Y Y' R f : ℝ} (hu : 0 ≤ u) (hP : 0 ≤ P) (hY : 0 ≤ Y) (h1 : f ≤ P * Y')
    (h2 : Y' ≤ Y * y) (h3 : P * (2 * u * y) ≤ R) : u * f ≤ R * Y / 2 := by
  have a1 : u * f ≤ u * (P * Y') := mul_le_mul_of_nonneg_left h1 hu
  have a2 : u * (P * Y') ≤ u * (P * (Y * y)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hP) hu
  have a3 : P * (2 * u * y) * Y ≤ R * Y := mul_le_mul_of_nonneg_right h3 hY
  have a4 : u * (P * (Y * y)) = P * (2 * u * y) * Y / 2 := by ring
  linarith only [a1, a2, a3, a4]

/-! ## The permutation of a word -/

/-- For every word there is a permutation `σ` of the sites whose orbits contain the components of the word, such that
the walks from `A` have at least `changes σ A / 2` conflicts, each at the price `2 u y`. -/
theorem exists_perm (hq : 1 < q) (W : List (Gate n)) :
    ∃ σ : Equiv.Perm (Fin n), (∀ e ∈ W, Reach σ e.fst e.snd) ∧
      ∀ y : ℝ, 1 ≤ y → 2 * moveRate q * y ≤ 1 → ∀ E A : Finset (Fin n),
        setAct q W (fun B => y ^ (symmDiff E B).card) A ≤
          (2 * moveRate q * y) ^ ((changes σ A + 1) / 2) * y ^ (symmDiff E A).card := by
  have hu : 0 ≤ moveRate q := (moveRate_pos' hq).le
  induction W using List.reverseRecOn with
  | nil =>
    refine ⟨Equiv.refl (Fin n), fun e he => ?_, fun y _ _ E A => ?_⟩
    · simp at he
    · have h0 : changes (Equiv.refl (Fin n)) A = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
        intro x _ hx
        exact hx Iff.rfl
      have h1 : (2 * moveRate q * y) ^ ((changes (Equiv.refl (Fin n)) A + 1) / 2) = 1 := by
        rw [h0]
        norm_num
      have h2 : setAct q [] (fun B => y ^ (symmDiff E B).card) A = y ^ (symmDiff E A).card := rfl
      have h3 : y ^ (symmDiff E A).card =
          (2 * moveRate q * y) ^ ((changes (Equiv.refl (Fin n)) A + 1) / 2) * y ^ (symmDiff E A).card := by
        rw [h1, one_mul]
      exact le_of_eq (h2.trans h3)
  | append_singleton S e ih =>
    obtain ⟨σ, hσ, hb⟩ := ih
    obtain ⟨τ, hτ, hmono, hch⟩ := exists_merge σ e.fst e.snd
    refine ⟨τ, fun g hg => ?_, fun y hy ht E A => ?_⟩
    · rcases List.mem_append.1 hg with hg | hg
      · exact hmono _ _ (hσ g hg)
      · rw [List.mem_singleton.1 hg]
        exact hτ
    · have hy0 : 0 ≤ y := zero_le_one.trans hy
      have ht0 : 0 ≤ 2 * moveRate q * y := mul_nonneg (mul_nonneg zero_le_two hu) hy0
      have hact : setAct q (S ++ [e]) (fun B => y ^ (symmDiff E B).card) A =
          setStep q e (setAct q S (fun B => y ^ (symmDiff E B).card)) A :=
        congrFun (setAct_append S [e] (fun B => y ^ (symmDiff E B).card)) A
      rw [hact]
      by_cases he : e.fst ∈ A ↔ e.snd ∈ A
      · have h1 : setStep q e (setAct q S (fun B => y ^ (symmDiff E B).card)) A =
            setAct q S (fun B => y ^ (symmDiff E B).card) A := by
          unfold setStep
          exact ite_eq_left he
        have h2 : changes τ A ≤ changes σ A := hch A he
        have h3 : (changes τ A + 1) / 2 ≤ (changes σ A + 1) / 2 := by omega
        rw [h1]
        exact (hb y hy ht E A).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0 ht h3) (pow_nonneg hy0 _))
      · have h1 : setStep q e (setAct q S (fun B => y ^ (symmDiff E B).card)) A =
            moveRate q * (setAct q S (fun B => y ^ (symmDiff E B).card) (insert e.fst (insert e.snd A)) +
              setAct q S (fun B => y ^ (symmDiff E B).card) ((A.erase e.fst).erase e.snd)) := by
          unfold setStep
          exact ite_eq_right he
        have half : ∀ (B : Finset (Fin n)) (z : Fin n), (∀ x, x ≠ z → (x ∈ B ↔ x ∈ A)) →
            (e.fst ∈ B ↔ e.snd ∈ B) →
            moveRate q * setAct q S (fun B => y ^ (symmDiff E B).card) B ≤
              (2 * moveRate q * y) ^ ((changes τ A + 1) / 2) * y ^ (symmDiff E A).card / 2 := by
          intro B z hz hB
          have h2 : changes τ A ≤ changes τ B + 2 := changes_le_add_two τ z hz
          have h3 : changes τ B ≤ changes σ B := hch B hB
          have h4 : (changes τ A + 1) / 2 ≤ (changes σ B + 1) / 2 + 1 := by omega
          have h5 : (2 * moveRate q * y) ^ ((changes σ B + 1) / 2) * (2 * moveRate q * y) ≤
              (2 * moveRate q * y) ^ ((changes τ A + 1) / 2) := by
            rw [← pow_succ]
            exact pow_le_pow_of_le_one ht0 ht h4
          have h6 : y ^ (symmDiff E B).card ≤ y ^ (symmDiff E A).card * y := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ hy (card_symmDiff_le_add_one E z hz)
          exact half_step hu (pow_nonneg ht0 _) (pow_nonneg hy0 _) (hb y hy ht E B) h6 h5
        obtain ⟨z, hz⟩ := exists_insert_diff he
        obtain ⟨z', hz'⟩ := exists_erase_diff he
        have h2 := half (insert e.fst (insert e.snd A)) z hz (insert_agree A e.fst e.snd)
        have h3 := half ((A.erase e.fst).erase e.snd) z' hz' (erase_agree A e.fst e.snd)
        rw [h1, mul_add]
        exact (add_le_add h2 h3).trans (le_of_eq (add_halves _))

/-! ## Two facts about `setAct` -/

theorem setAct_const_mul (M : ℝ) (W : List (Gate n)) :
    ∀ (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)), setAct q W (fun B => M * c B) A = M * setAct q W c A := by
  induction W with
  | nil => exact fun _ _ => rfl
  | cons e S ih =>
    intro c A
    have h : setStep q e (fun B => M * c B) = fun B => M * setStep q e c B := by
      refine funext fun B => ?_
      show setStep q e (fun B => M * c B) B = M * setStep q e c B
      by_cases hB : e.fst ∈ B ↔ e.snd ∈ B
      · have a1 : setStep q e (fun B => M * c B) B = M * c B := by
          unfold setStep
          exact ite_eq_left hB
        have a2 : setStep q e c B = c B := by
          unfold setStep
          exact ite_eq_left hB
        rw [a1, a2]
      · have a1 : setStep q e (fun B => M * c B) B = moveRate q *
            (M * c (insert e.fst (insert e.snd B)) + M * c ((B.erase e.fst).erase e.snd)) := by
          unfold setStep
          exact ite_eq_right hB
        have a2 : setStep q e c B =
            moveRate q * (c (insert e.fst (insert e.snd B)) + c ((B.erase e.fst).erase e.snd)) := by
          unfold setStep
          exact ite_eq_right hB
        rw [a1, a2]
        ring
    have h1 : setAct q (e :: S) (fun B => M * c B) A = setAct q S (setStep q e (fun B => M * c B)) A := rfl
    have h2 : setAct q (e :: S) c A = setAct q S (setStep q e c) A := rfl
    rw [h1, h2, h]
    exact ih (setStep q e c) A

/-- The empty set and the set of all sites are fixed. -/
theorem setAct_of_not_transient {A : Finset (Fin n)} (hA : ¬Transient A) (W : List (Gate n)) :
    ∀ c : Finset (Fin n) → ℝ, setAct q W c A = c A := by
  have hall : ∀ i j : Fin n, i ∈ A ↔ j ∈ A := by
    intro i j
    by_cases h0 : A = ∅
    · rw [h0]
      exact iff_of_false (notMem_empty i) (notMem_empty j)
    · have h1 : A = univ := by
        by_contra h1
        exact hA ⟨h0, h1⟩
      rw [h1]
      exact iff_of_true (mem_univ i) (mem_univ j)
  induction W with
  | nil => exact fun _ => rfl
  | cons e S ih =>
    intro c
    have h1 : setAct q (e :: S) c A = setAct q S (setStep q e c) A := rfl
    have h2 : setStep q e c A = c A := by
      unfold setStep
      exact ite_eq_left (hall e.fst e.snd)
    rw [h1, ih (setStep q e c), h2]

end SiteOrder

/-! ## The order of a connected word -/

theorem exists_order (hq : 1 < q) (W : List (Gate n)) (hW : ConnectedWord W) :
    ∃ F : List (Fin n), IsOrder F ∧ ∀ y : ℝ, 1 ≤ y → 2 * moveRate q * y ≤ 1 →
      StepBound F y (fun m => (2 * moveRate q * y) ^ ((m + 1) / 2)) (setAct q W) := by
  have hW' : (gateGraph W).Connected := hW
  obtain ⟨σ, hσ, hb⟩ := SiteOrder.exists_perm hq W
  obtain ⟨x⟩ := hW'.nonempty
  obtain ⟨F, hF, hcut⟩ := SiteOrder.exists_orbit_order σ x (SiteOrder.reach_of_connected hW' hσ x)
  refine ⟨F, hF, fun y hy ht => ⟨setAct_mono hq W, fun E A m _ _ hmF => ?_⟩⟩
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hu : 0 ≤ moveRate q := (SiteOrder.moveRate_pos' hq).le
  have ht0 : 0 ≤ 2 * moveRate q * y := mul_nonneg (mul_nonneg zero_le_two hu) hy0
  have hle : (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0) ≤
      fun B => y ^ (symmDiff E B).card := by
    intro B
    show (if Transient B then y ^ (symmDiff E B).card else 0) ≤ y ^ (symmDiff E B).card
    by_cases hB : Transient B
    · exact le_of_eq (ite_eq_left hB)
    · rw [ite_eq_right hB]
      exact pow_nonneg hy0 _
  have h1 : setAct q W (fun B => if Transient B then y ^ (symmDiff E B).card else 0) A ≤
      setAct q W (fun B => y ^ (symmDiff E B).card) A := setAct_mono hq W hle A
  have h2 : (m + 1) / 2 ≤ (SiteOrder.changes σ A + 1) / 2 := by
    have h := hcut A
    omega
  have h3 : (2 * moveRate q * y) ^ ((SiteOrder.changes σ A + 1) / 2) * y ^ (symmDiff E A).card ≤
      (2 * moveRate q * y) ^ ((m + 1) / 2) * y ^ (symmDiff E A).card :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0 ht h2) (pow_nonneg hy0 _)
  exact (h1.trans (hb y hy ht E A)).trans h3

/-- A connected word costs every transient set a factor `2u`. -/
theorem setAct_transient_le (hq : 1 < q) (W : List (Gate n)) (hW : ConnectedWord W) {c : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hc : ∀ A, c A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    setAct q W c A ≤ if Transient A then 2 * moveRate q * M else 0 := by
  by_cases hA : Transient A
  · have hW' : (gateGraph W).Connected := hW
    obtain ⟨σ, hσ, hb⟩ := SiteOrder.exists_perm hq W
    have hu : 0 ≤ moveRate q := (SiteOrder.moveRate_pos' hq).le
    have ht0 : 0 ≤ 2 * moveRate q := mul_nonneg zero_le_two hu
    have ht1 : 2 * moveRate q ≤ 1 := SiteOrder.two_moveRate_le_one q
    have hch : 1 ≤ SiteOrder.changes σ A :=
      SiteOrder.one_le_changes (SiteOrder.reach_of_connected hW' hσ) hA
    have hle : c ≤ fun B => M * (1 : ℝ) ^ (symmDiff A B).card := by
      intro B
      have h0 : M * (1 : ℝ) ^ (symmDiff A B).card = M := by rw [one_pow, mul_one]
      have h1 : c B ≤ M := by
        by_cases hB : Transient B
        · exact (hc B).trans (le_of_eq (ite_eq_left hB))
        · exact ((hc B).trans (le_of_eq (ite_eq_right hB))).trans hM
      exact h1.trans (le_of_eq h0.symm)
    have h1 : setAct q W c A ≤ setAct q W (fun B => M * (1 : ℝ) ^ (symmDiff A B).card) A :=
      setAct_mono hq W hle A
    have h2 : setAct q W (fun B => M * (1 : ℝ) ^ (symmDiff A B).card) A =
        M * setAct q W (fun B => (1 : ℝ) ^ (symmDiff A B).card) A :=
      SiteOrder.setAct_const_mul M W (fun B => (1 : ℝ) ^ (symmDiff A B).card) A
    have ht1' : 2 * moveRate q * 1 ≤ 1 := by
      rw [mul_one]
      exact ht1
    have h3 : setAct q W (fun B => (1 : ℝ) ^ (symmDiff A B).card) A ≤
        (2 * moveRate q * 1) ^ ((SiteOrder.changes σ A + 1) / 2) * (1 : ℝ) ^ (symmDiff A A).card :=
      hb 1 le_rfl ht1' A A
    have h4 : (2 * moveRate q * 1) ^ ((SiteOrder.changes σ A + 1) / 2) * (1 : ℝ) ^ (symmDiff A A).card ≤
        2 * moveRate q := by
      have h5 : 1 ≤ (SiteOrder.changes σ A + 1) / 2 := by omega
      have h6 : (2 * moveRate q) ^ ((SiteOrder.changes σ A + 1) / 2) ≤ (2 * moveRate q) ^ 1 :=
        pow_le_pow_of_le_one ht0 ht1 h5
      simp only [one_pow, mul_one]
      rw [pow_one] at h6
      exact h6
    have h7 : setAct q W c A ≤ 2 * moveRate q * M := by
      calc setAct q W c A ≤ setAct q W (fun B => M * (1 : ℝ) ^ (symmDiff A B).card) A := h1
        _ = M * setAct q W (fun B => (1 : ℝ) ^ (symmDiff A B).card) A := h2
        _ ≤ M * (2 * moveRate q) := mul_le_mul_of_nonneg_left (h3.trans h4) hM
        _ = 2 * moveRate q * M := by ring
    exact h7.trans (le_of_eq (ite_eq_left hA).symm)
  · have h1 : setAct q W c A = c A := SiteOrder.setAct_of_not_transient hA W c
    rw [h1, ite_eq_right hA]
    exact (hc A).trans (le_of_eq (ite_eq_right hA))

end BlockEquilibration.Collision

end
