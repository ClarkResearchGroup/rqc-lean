import Mathlib

/-!
# Spaces of functions on permutations closed under left translations

Let `W` be a nonzero space of functions `f` on the permutations of a set with at least six points. Suppose that `W` is
closed under the left translations `f ↦ f (g ·)`, that every `f ∈ W` satisfies `f (x (p q)) = f x` for one fixed
transposition `(p q)`, and that every `f ∈ W` has sum `0`.

* **`exists_orthogonal_family`**: if the set contains `m ≥ 2` disjoint pairs `{a i, b i}`, then `W` contains `m`
  nonzero functions that are pairwise orthogonal.

## Proof

* `exists_sign_pair`: some nonzero `v ∈ W` changes sign under one transposition and is invariant under a disjoint one.
  Otherwise all transpositions act in the same way on `W`, hence trivially, because `x (p q) = (x p  x q) x`. Then the
  functions in `W` are constant, and they are `0` because their sum is `0`.
* `exists_joint_sign`: the transpositions `(a i  b i)` commute, so `v` can be chosen with a sign `e i` under each of them.
* A permutation of the pairs permutes the signs. Since `e` takes both values, `m` such permutations give pairwise
  different sign patterns (`exists_separating_perms`), and functions with different signs under a transposition are
  orthogonal (`sum_eq_zero_of_sign_ne`).
-/

open Equiv Function

noncomputable section

namespace StrongKDesign

namespace PermSpaces

/-! ## Permutations with prescribed values -/

/-- Between two injective families of `r` points there is a permutation that maps one to the other. -/
theorem exists_perm_apply_eq_fin {α : Type*} [DecidableEq α] : ∀ {r : ℕ} (u u' : Fin r → α), Injective u →
    Injective u' → ∃ g : Perm α, ∀ i, g (u i) = u' i
  | 0, _, _, _, _ => ⟨1, fun i => i.elim0⟩
  | r + 1, u, u', hu, hu' => by
    obtain ⟨g, hg⟩ := exists_perm_apply_eq_fin (fun i : Fin r => u i.castSucc) (fun i => u' i.castSucc)
      (hu.comp (Fin.castSucc_injective r)) (hu'.comp (Fin.castSucc_injective r))
    refine ⟨swap (g (u (Fin.last r))) (u' (Fin.last r)) * g, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Perm.mul_apply, swap_apply_left]
    · have h : g (u j.castSucc) = u' j.castSucc := hg j
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne, h]
      · exact fun h1 => (Fin.castSucc_lt_last j).ne (hu (g.injective h1))
      · exact fun h1 => (Fin.castSucc_lt_last j).ne (hu' (h.symm.trans h1))

/-- The same for families indexed by a finite type. -/
theorem exists_perm_apply_eq {α ι : Type*} [DecidableEq α] [Fintype ι] {u u' : ι → α} (hu : Injective u)
    (hu' : Injective u') : ∃ g : Perm α, ∀ i, g (u i) = u' i := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨g, hg⟩ := exists_perm_apply_eq_fin (u ∘ e) (u' ∘ e) (hu.comp e.injective) (hu'.comp e.injective)
  refine ⟨g, fun i => ?_⟩
  have h := hg (e.symm i)
  rwa [Function.comp_apply, Function.comp_apply, e.apply_symm_apply] at h

section Swap

variable {α : Type*} [DecidableEq α]

theorem mul_swap_mul (g x : Perm α) (a b : α) : g * (swap a b * x) = swap (g a) (g b) * (g * x) := by
  rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc]

theorem swap_mul_swap_mul (a b : α) (x : Perm α) : swap a b * (swap a b * x) = x := by
  rw [← mul_assoc, swap_mul_self, one_mul]

theorem swap_mul_comm_of_ne {a b c d : α} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : Perm α) :
    swap c d * (swap a b * x) = swap a b * (swap c d * x) := by
  rw [mul_swap_mul, swap_apply_of_ne_of_ne hac had, swap_apply_of_ne_of_ne hbc hbd]

end Swap

/-! ## Signs -/

/-- The number `1` for `true` and `-1` for `false`. -/
def sg (e : Bool) : ℂ := if e then 1 else -1

@[simp] theorem sg_true : sg true = 1 := rfl
@[simp] theorem sg_false : sg false = -1 := by simp [sg]

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `u` is multiplied by the sign `e` under the left translation by `t`. -/
def HasSign (t : Perm α) (u : Perm α → ℂ) (e : Bool) : Prop := ∀ x, u (t * x) = sg e * u x

omit [Fintype α] [DecidableEq α] in
/-- A function with both signs is `0`. -/
theorem HasSign.eq_zero {t : Perm α} {u : Perm α → ℂ} (h1 : HasSign t u true) (h2 : HasSign t u false) : u = 0 := by
  funext x
  have h := (h1 x).symm.trans (h2 x)
  rw [sg_true, sg_false] at h
  have h' : u x = 0 := by linear_combination h / 2
  exact h'

/-- Functions with different signs under a translation are orthogonal. -/
theorem sum_eq_zero_of_sign_ne {t : Perm α} {u u' : Perm α → ℂ} {e e' : Bool} (h : HasSign t u e)
    (h' : HasSign t u' e') (hne : e ≠ e') : ∑ x, star (u x) * u' x = 0 := by
  have h1 : ∑ x, star (u (t * x)) * u' (t * x) = ∑ x, star (u x) * u' x :=
    Equiv.sum_comp (Equiv.mulLeft t) fun x => star (u x) * u' x
  have h2 : ∑ x, star (u (t * x)) * u' (t * x) = -∑ x, star (u x) * u' x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h x, h' x]
    cases e <;> cases e' <;> simp_all
  linear_combination (h2 - h1) / 2

/-! ## A function with two different signs -/

/-- Some nonzero function of `W` changes sign under one transposition and is invariant under a disjoint one. -/
theorem exists_sign_pair {W : Submodule ℂ (Perm α → ℂ)} (hcard : 6 ≤ Fintype.card α)
    (hL : ∀ (g : Perm α), ∀ f ∈ W, (fun x => f (g * x)) ∈ W) {p q : α} (hpq : p ≠ q)
    (hR : ∀ f ∈ W, ∀ x, f (x * swap p q) = f x) (h0 : ∀ f ∈ W, ∑ x, f x = 0) {f : Perm α → ℂ} (hf : f ∈ W)
    (hne : f ≠ 0) :
    ∃ a b c d : α, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      ∃ v ∈ W, v ≠ 0 ∧ HasSign (swap a b) v false ∧ HasSign (swap c d) v true := by
  by_contra hcon
  -- the function `(1 - s) (1 + t) f` vanishes for disjoint transpositions `s = (a b)` and `t = (c d)`
  have key : ∀ a b c d : α, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → ∀ x,
      f x + f (swap c d * x) - f (swap a b * x) - f (swap c d * (swap a b * x)) = 0 := by
    intro a b c d hd x
    have hv : (fun x => f x + f (swap c d * x) - f (swap a b * x) - f (swap c d * (swap a b * x))) ∈ W :=
      W.sub_mem (W.sub_mem (W.add_mem hf (hL _ f hf)) (hL _ f hf)) (hL (swap a b) _ (hL (swap c d) f hf))
    by_contra hx
    refine hcon ⟨a, b, c, d, hd, _, hv, fun h => hx (congrFun h x), fun y => ?_, fun y => ?_⟩
    · beta_reduce
      rw [swap_mul_swap_mul, sg_false]
      ring
    · beta_reduce
      obtain ⟨_, h2, h3, h4, h5, _⟩ := hd
      rw [swap_mul_swap_mul, ← swap_mul_comm_of_ne h2 h3 h4 h5, swap_mul_swap_mul, sg_true]
      ring
  -- so disjoint transpositions act in the same way
  have hdis : ∀ a b c d : α, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) → ∀ x,
      f (swap a b * x) = f (swap c d * x) := by
    intro a b c d hd x
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    have e1 := key a b c d ⟨h1, h2, h3, h4, h5, h6⟩ x
    have e2 := key c d a b ⟨h6, h2.symm, h4.symm, h3.symm, h5.symm, h1⟩ x
    rw [swap_mul_comm_of_ne h2 h3 h4 h5] at e1
    linear_combination (e2 - e1) / 2
  -- and so do any two transpositions
  have hall : ∀ a b c d : α, a ≠ b → c ≠ d → ∀ x, f (swap a b * x) = f (swap c d * x) := by
    intro a b c d hab hcd x
    have hc : 1 < (({a, b, c, d} : Finset α)ᶜ).card := by
      have h4 : ({a, b, c, d} : Finset α).card ≤ 4 := Finset.card_le_four
      rw [Finset.card_compl]
      omega
    obtain ⟨e, he, e', he', hee⟩ := Finset.one_lt_card.1 hc
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at he he'
    obtain ⟨a1, a2, a3, a4⟩ := he
    obtain ⟨b1, b2, b3, b4⟩ := he'
    exact (hdis a b e e' ⟨hab, Ne.symm a1, Ne.symm b1, Ne.symm a2, Ne.symm b2, hee⟩ x).trans
      (hdis c d e e' ⟨hcd, Ne.symm a3, Ne.symm b3, Ne.symm a4, Ne.symm b4, hee⟩ x).symm
  -- hence they act trivially
  have htriv : ∀ a b : α, a ≠ b → ∀ x, f (swap a b * x) = f x := by
    intro a b hab x
    rw [hall a b (x p) (x q) hab (fun h => hpq (x.injective h)) x, ← Equiv.mul_swap_eq_swap_mul]
    exact hR f hf x
  have hconst : ∀ g : Perm α, f g = f 1 := fun g =>
    Equiv.Perm.swap_induction_on (motive := fun g => f g = f 1) g rfl
      fun g x y hxy ih => (htriv x y hxy g).trans ih
  have hs := h0 f hf
  rw [Finset.sum_congr rfl fun g _ => hconst g, Finset.sum_const, nsmul_eq_mul] at hs
  have h1 : f 1 = 0 := (mul_eq_zero.1 hs).resolve_left (by
    rw [Finset.card_univ]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact hne (funext fun g => (hconst g).trans h1)

/-! ## A sign under every pair -/

section Family

variable {m : ℕ} {a b : Fin m → α}

omit [Fintype α] [DecidableEq α] in
theorem pair_ne (hab : Injective (Sum.elim a b)) {i k : Fin m} (hik : i ≠ k) :
    a i ≠ a k ∧ a i ≠ b k ∧ b i ≠ a k ∧ b i ≠ b k :=
  ⟨fun h => hik (Sum.inl_injective (hab (a₁ := Sum.inl i) (a₂ := Sum.inl k) h)),
    fun h => Sum.inl_ne_inr (hab (a₁ := Sum.inl i) (a₂ := Sum.inr k) h),
    fun h => Sum.inr_ne_inl (hab (a₁ := Sum.inr i) (a₂ := Sum.inl k) h),
    fun h => hik (Sum.inr_injective (hab (a₁ := Sum.inr i) (a₂ := Sum.inr k) h))⟩

omit [Fintype α] [DecidableEq α] in
theorem pair_ne_self (hab : Injective (Sum.elim a b)) (i : Fin m) : a i ≠ b i :=
  fun h => Sum.inl_ne_inr (hab (a₁ := Sum.inl i) (a₂ := Sum.inr i) h)

omit [Fintype α] in
/-- The transpositions of the pairs commute. -/
theorem pair_swap_comm (hab : Injective (Sum.elim a b)) (i k : Fin m) (x : Perm α) :
    swap (a k) (b k) * (swap (a i) (b i) * x) = swap (a i) (b i) * (swap (a k) (b k) * x) := by
  rcases eq_or_ne i k with rfl | h
  · rfl
  · obtain ⟨h1, h2, h3, h4⟩ := pair_ne hab h
    exact swap_mul_comm_of_ne h1 h2 h3 h4 x

/-- A nonzero function with a sign under every transposition `(a i  b i)`, for which both signs occur. -/
theorem exists_joint_sign {W : Submodule ℂ (Perm α → ℂ)} (hcard : 6 ≤ Fintype.card α)
    (hL : ∀ (g : Perm α), ∀ f ∈ W, (fun x => f (g * x)) ∈ W) {p q : α} (hpq : p ≠ q)
    (hR : ∀ f ∈ W, ∀ x, f (x * swap p q) = f x) (h0 : ∀ f ∈ W, ∑ x, f x = 0) {f : Perm α → ℂ} (hf : f ∈ W)
    (hne : f ≠ 0) (hab : Injective (Sum.elim a b)) {i₀ i₁ : Fin m} (hi : i₀ ≠ i₁) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ e : Fin m → Bool, e i₀ = false ∧ e i₁ = true ∧ ∀ i, HasSign (swap (a i) (b i)) v (e i) := by
  obtain ⟨A, B, C, D, ⟨h1, h2, h3, h4, h5, h6⟩, v, hv, hv0, hs, ht⟩ :=
    exists_sign_pair hcard hL hpq hR h0 hf hne
  -- move the two transpositions to the pairs `i₀` and `i₁`
  obtain ⟨n1, n2, n3, n4⟩ := pair_ne hab hi
  have hu : Injective ![a i₀, b i₀, a i₁, b i₁] := by
    have k1 := pair_ne_self hab i₀
    have k2 := pair_ne_self hab i₁
    -- `simp_all` would rewrite `hab` and lose `k1`, `k2`
    clear hab
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have hu' : Injective ![A, B, C, D] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  obtain ⟨g, hg⟩ := exists_perm_apply_eq hu hu'
  have g0 : g (a i₀) = A := hg 0
  have g1 : g (b i₀) = B := hg 1
  have g2 : g (a i₁) = C := hg 2
  have g3 : g (b i₁) = D := hg 3
  have hstart : ∃ v ∈ W, v ≠ 0 ∧ HasSign (swap (a i₀) (b i₀)) v false ∧ HasSign (swap (a i₁) (b i₁)) v true := by
    refine ⟨_, hL g v hv, fun h => hv0 (funext fun x => ?_), fun x => ?_, fun x => ?_⟩
    · have h' := congrFun h (g⁻¹ * x)
      beta_reduce at h'
      rwa [mul_inv_cancel_left] at h'
    · beta_reduce
      rw [mul_swap_mul, g0, g1, hs]
    · beta_reduce
      rw [mul_swap_mul, g2, g3, ht]
  -- add the other transpositions one by one
  have hstep : ∀ S : Finset (Fin m), ∃ v ∈ W, v ≠ 0 ∧ HasSign (swap (a i₀) (b i₀)) v false ∧
      HasSign (swap (a i₁) (b i₁)) v true ∧ ∀ i ∈ S, ∃ e, HasSign (swap (a i) (b i)) v e := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨v, k1, k2, k3, k4⟩ := hstart
      exact ⟨v, k1, k2, k3, k4, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i S _ ih =>
      obtain ⟨v, k1, k2, k3, k4, k5⟩ := ih
      -- the sum of `v` and its translate by the new transposition keeps all signs
      have hkeep : ∀ (k : Fin m) (e : Bool), HasSign (swap (a k) (b k)) v e →
          HasSign (swap (a k) (b k)) (fun x => v x + v (swap (a i) (b i) * x)) e := by
        intro k e hk x
        beta_reduce
        rw [pair_swap_comm hab k i, hk, hk]
        ring
      by_cases hz : (fun x => v x + v (swap (a i) (b i) * x)) = 0
      · refine ⟨v, k1, k2, k3, k4, fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · refine ⟨false, fun x => ?_⟩
          have h := congrFun hz x
          beta_reduce at h
          rw [Pi.zero_apply] at h
          rw [sg_false]
          linear_combination h
        · exact k5 k hk
      · refine ⟨_, W.add_mem k1 (hL (swap (a i) (b i)) v k1), hz, hkeep _ _ k3, hkeep _ _ k4, fun k hk => ?_⟩
        rcases Finset.mem_insert.1 hk with rfl | hk
        · refine ⟨true, fun x => ?_⟩
          simp only [Pi.add_apply]
          rw [swap_mul_swap_mul, sg_true]
          ring
        · obtain ⟨e, he⟩ := k5 k hk
          exact ⟨e, hkeep k e he⟩
  obtain ⟨v, k1, k2, k3, k4, k5⟩ := hstep Finset.univ
  choose e he using fun i => k5 i (Finset.mem_univ i)
  refine ⟨v, k1, k2, e, ?_, ?_, he⟩
  · by_contra h
    have h' := he i₀
    rw [Bool.of_not_eq_false h] at h'
    exact k2 (h'.eq_zero k3)
  · by_contra h
    have h' := he i₁
    rw [Bool.of_not_eq_true h] at h'
    exact k2 (k4.eq_zero h')

end Family

/-! ## Permuting the signs -/

/-- If `e` takes both values on `Fin m`, then `m` permutations of `Fin m` turn `e` into pairwise different functions. -/
theorem exists_separating_perms {m : ℕ} {e : Fin m → Bool} {i₀ i₁ : Fin m} (h0 : e i₀ = false) (h1 : e i₁ = true) :
    ∃ π : Fin m → Perm (Fin m), ∀ k l, k ≠ l → ∃ i, e (π k i) ≠ e (π l i) := by
  have h01 : i₀ ≠ i₁ := fun h => by rw [h, h1] at h0; exact Bool.noConfusion h0
  let π : Fin m → Perm (Fin m) := fun k => if k = i₀ then 1 else if e k = true then swap i₀ k else swap i₁ k
  have p0 : π i₀ = 1 := by simp [π]
  have pt : ∀ k, e k = true → π k = swap i₀ k := fun k hk => by
    have : k ≠ i₀ := fun h => by rw [h, h0] at hk; exact Bool.noConfusion hk
    simp [π, this, hk]
  have pf : ∀ k, k ≠ i₀ → e k = false → π k = swap i₁ k := fun k h hk => by simp [π, h, hk]
  -- the ordered cases
  have c1 : ∀ l, l ≠ i₀ → ∃ i, e (π i₀ i) ≠ e (π l i) := by
    intro l hl
    rcases Bool.eq_false_or_eq_true (e l) with h | h
    · refine ⟨i₀, ?_⟩
      rw [p0, pt l h, Perm.one_apply, swap_apply_left, h0, h]
      exact Bool.false_ne_true
    · refine ⟨l, ?_⟩
      rw [p0, pf l hl h, Perm.one_apply, swap_apply_right, h1, h]
      exact Bool.false_ne_true
  have c2 : ∀ k l, e k = true → e l = false → l ≠ i₀ → ∃ i, e (π k i) ≠ e (π l i) := by
    intro k l hk hl hl0
    refine ⟨i₀, ?_⟩
    rw [pt k hk, pf l hl0 hl, swap_apply_left, swap_apply_of_ne_of_ne h01 hl0.symm, hk, h0]
    exact Bool.false_ne_true.symm
  refine ⟨π, fun k l hkl => ?_⟩
  by_cases hk0 : k = i₀
  · subst hk0
    exact c1 l hkl.symm
  by_cases hl0 : l = i₀
  · subst hl0
    obtain ⟨i, hi⟩ := c1 k hkl
    exact ⟨i, hi.symm⟩
  rcases Bool.eq_false_or_eq_true (e k) with hk | hk <;> rcases Bool.eq_false_or_eq_true (e l) with hl | hl
  · refine ⟨k, ?_⟩
    rw [pt k hk, pt l hl, swap_apply_right, swap_apply_of_ne_of_ne hk0 hkl, h0, hk]
    exact Bool.false_ne_true
  · exact c2 k l hk hl hl0
  · obtain ⟨i, hi⟩ := c2 l k hl hk hk0
    exact ⟨i, hi.symm⟩
  · refine ⟨k, ?_⟩
    have hk1 : k ≠ i₁ := fun h => by rw [h, h1] at hk; exact Bool.noConfusion hk
    rw [pf k hk0 hk, pf l hl0 hl, swap_apply_right, swap_apply_of_ne_of_ne hk1 hkl, h1, hk]
    exact Bool.false_ne_true.symm

/-- **Many orthogonal functions.** A nonzero space `W` of functions on the permutations of at least six points, closed
under left translations, whose members have sum `0` and are invariant under the right multiplication by one fixed
transposition, contains `m` nonzero pairwise orthogonal functions, if there are `m ≥ 2` disjoint pairs of points. -/
theorem exists_orthogonal_family {W : Submodule ℂ (Perm α → ℂ)} (hcard : 6 ≤ Fintype.card α)
    (hL : ∀ (g : Perm α), ∀ f ∈ W, (fun x => f (g * x)) ∈ W) {p q : α} (hpq : p ≠ q)
    (hR : ∀ f ∈ W, ∀ x, f (x * swap p q) = f x) (h0 : ∀ f ∈ W, ∑ x, f x = 0) {f : Perm α → ℂ} (hf : f ∈ W)
    (hne : f ≠ 0) {m : ℕ} {a b : Fin m → α} (hab : Injective (Sum.elim a b)) (hm : 2 ≤ m) :
    ∃ w : Fin m → Perm α → ℂ, (∀ k, w k ∈ W ∧ w k ≠ 0) ∧ ∀ k l, k ≠ l → ∑ x, star (w k x) * w l x = 0 := by
  have hi : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => absurd (congrArg Fin.val h) (by simp)
  obtain ⟨v, hv, hv0, e, e0, e1, he⟩ := exists_joint_sign hcard hL hpq hR h0 hf hne hab hi
  obtain ⟨π, hπ⟩ := exists_separating_perms e0 e1
  have hg : ∀ k, ∃ g : Perm α, ∀ s : Fin m ⊕ Fin m, g (Sum.elim a b s) = Sum.elim a b (Sum.map (π k) (π k) s) :=
    fun k => exists_perm_apply_eq hab (hab.comp ((π k).injective.sumMap (π k).injective))
  choose g hg using hg
  have hsign : ∀ k i, HasSign (swap (a i) (b i)) (fun x => v (g k * x)) (e (π k i)) := by
    intro k i x
    have h1 : g k (a i) = a (π k i) := hg k (Sum.inl i)
    have h2 : g k (b i) = b (π k i) := hg k (Sum.inr i)
    beta_reduce
    rw [mul_swap_mul, h1, h2, he]
  refine ⟨fun k x => v (g k * x), fun k => ⟨hL (g k) v hv, fun h => hv0 (funext fun x => ?_)⟩, fun k l hkl => ?_⟩
  · have h' := congrFun h ((g k)⁻¹ * x)
    beta_reduce at h'
    rwa [mul_inv_cancel_left] at h'
  · obtain ⟨i, hi⟩ := hπ k l hkl
    exact sum_eq_zero_of_sign_ne (hsign k i) (hsign l i) hi

end PermSpaces

end StrongKDesign
