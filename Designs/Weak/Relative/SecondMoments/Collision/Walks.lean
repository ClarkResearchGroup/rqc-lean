import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Repeated steps win against the cuts

Step 6 of the plan. `iterate_le`: let `f` be a function on sets that vanishes at the empty set and the set of all sites
and satisfies `f B ≤ K R^(cuts F E) y^|E Δ B|` for every `E`. If one step satisfies `StepBound` with the factor `κ m`
and `R^m (κ m)^k ≤ 2^(-m)` for all `m ≥ 1`, then `k` steps bring `f` below `K`.

`Walks.guarded F m T f j` is the part of `T^j f` that comes from walks on which every set has at least `m` cuts. The
difference of these parts for `m` and `m + 1` comes from the walks whose smallest number of cuts is `m`. It is at most
`K R^m (κ m)^j` (`Walks.guarded_sub_le`): before the first set `E` with exactly `m` cuts the step is used without a
charge for the changed sites, and from then on the bound on `f` is used at `E`. The sum over `m` is the claim.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

namespace Walks

/-! ## Cuts of transient sets -/

theorem cuts_cons_cons (A : Finset (Fin n)) (a c : Fin n) (F : List (Fin n)) :
    cuts (a :: c :: F) A = (if a ∈ A ↔ c ∈ A then 0 else 1) + cuts (c :: F) A := rfl

theorem iff_of_cuts_eq_zero (A : Finset (Fin n)) (F : List (Fin n)) :
    ∀ a : Fin n, cuts (a :: F) A = 0 → ∀ b ∈ F, (a ∈ A ↔ b ∈ A) := by
  induction F with
  | nil =>
    intro a _ b hb
    cases hb
  | cons c F ih =>
    intro a h b hb
    rw [cuts_cons_cons] at h
    have h1 : a ∈ A ↔ c ∈ A := by
      by_contra hne
      rw [ite_eq_right hne] at h
      omega
    rw [ite_eq_left h1, Nat.zero_add] at h
    rcases List.mem_cons.1 hb with h3 | h3
    · rw [h3]
      exact h1
    · exact h1.trans (ih c h b h3)

theorem one_le_cuts {F : List (Fin n)} (hF : IsOrder F) {A : Finset (Fin n)} (hA : Transient A) : 1 ≤ cuts F A := by
  by_contra hlt
  have h0 : cuts F A = 0 := by omega
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hA.1
  cases F with
  | nil =>
    have h1 : x ∈ ([] : List (Fin n)) := hF.2 x
    cases h1
  | cons a F =>
    have key : ∀ b : Fin n, a ∈ A ↔ b ∈ A := by
      intro b
      rcases List.mem_cons.1 (hF.2 b) with h | h
      · rw [h]
      · exact iff_of_cuts_eq_zero A F a h0 b h
    exact hA.2 (Finset.eq_univ_iff_forall.2 fun b => (key b).1 ((key x).2 hx))

theorem cuts_cons_le (A : Finset (Fin n)) (F : List (Fin n)) : ∀ a : Fin n, cuts (a :: F) A ≤ F.length := by
  induction F with
  | nil =>
    intro a
    have h : cuts [a] A = 0 := rfl
    exact (le_of_eq h).trans (Nat.zero_le _)
  | cons c F ih =>
    intro a
    have h1 : (if a ∈ A ↔ c ∈ A then (0 : ℕ) else 1) ≤ 1 := by
      by_cases h : a ∈ A ↔ c ∈ A
      · rw [ite_eq_left h]
        exact Nat.zero_le 1
      · exact le_of_eq (ite_eq_right h)
    rw [cuts_cons_cons, List.length_cons]
    calc (if a ∈ A ↔ c ∈ A then (0 : ℕ) else 1) + cuts (c :: F) A ≤ 1 + F.length := Nat.add_le_add h1 (ih c)
      _ = F.length + 1 := Nat.add_comm _ _

theorem cuts_le_length (A : Finset (Fin n)) (F : List (Fin n)) : cuts F A ≤ F.length := by
  cases F with
  | nil =>
    have h : cuts ([] : List (Fin n)) A = 0 := rfl
    exact (le_of_eq h).trans (Nat.zero_le _)
  | cons a F =>
    rw [List.length_cons]
    exact (cuts_cons_le A F a).trans (Nat.le_succ _)

theorem not_transient_empty : ¬Transient (∅ : Finset (Fin n)) := fun h => h.1 rfl

theorem not_transient_univ : ¬Transient (univ : Finset (Fin n)) := fun h => h.2 rfl

theorem eq_of_not_transient {A : Finset (Fin n)} (h : ¬Transient A) : A = ∅ ∨ A = univ := by
  by_cases h1 : A = ∅
  · exact Or.inl h1
  · by_cases h2 : A = univ
    · exact Or.inr h2
    · exact absurd ⟨h1, h2⟩ h

/-! ## Walks with many cuts -/

/-- The part of `T^j f` that comes from walks on which every set has at least `m` cuts. -/
def guarded (F : List (Fin n)) (m : ℕ) (T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ) (f : Finset (Fin n) → ℝ) :
    ℕ → Finset (Fin n) → ℝ
  | 0 => fun B => if Transient B ∧ m ≤ cuts F B then f B else 0
  | j + 1 => fun B => if Transient B ∧ m ≤ cuts F B then T (guarded F m T f j) B else 0

variable {F : List (Fin n)} {m : ℕ} {T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ} {f : Finset (Fin n) → ℝ}

theorem guarded_zero (F : List (Fin n)) (m : ℕ) (T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ)
    (f : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    guarded F m T f 0 B = if Transient B ∧ m ≤ cuts F B then f B else 0 := rfl

theorem guarded_succ (F : List (Fin n)) (m : ℕ) (T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ)
    (f : Finset (Fin n) → ℝ) (j : ℕ) (B : Finset (Fin n)) :
    guarded F m T f (j + 1) B = if Transient B ∧ m ≤ cuts F B then T (guarded F m T f j) B else 0 := rfl

theorem guarded_of_not {B : Finset (Fin n)} (h : ¬(Transient B ∧ m ≤ cuts F B)) (j : ℕ) : guarded F m T f j B = 0 := by
  cases j with
  | zero => exact (guarded_zero F m T f B).trans (ite_eq_right h)
  | succ j => exact (guarded_succ F m T f j B).trans (ite_eq_right h)

theorem guarded_zero_of {B : Finset (Fin n)} (h : Transient B ∧ m ≤ cuts F B) : guarded F m T f 0 B = f B :=
  (guarded_zero F m T f B).trans (ite_eq_left h)

theorem guarded_succ_of {B : Finset (Fin n)} (h : Transient B ∧ m ≤ cuts F B) (j : ℕ) :
    guarded F m T f (j + 1) B = T (guarded F m T f j) B :=
  (guarded_succ F m T f j B).trans (ite_eq_left h)

/-- One step on a function that is bounded by a multiple of `y^|E Δ B|` on transient sets. -/
theorem step_le {y : ℝ} {κ : ℕ → ℝ} (hT : StepBound F y κ T) (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    {g : Finset (Fin n) → ℝ} {c : ℝ} (hc : 0 ≤ c) {E A : Finset (Fin n)} (hm : 1 ≤ m) (hA : Transient A)
    (hcut : m ≤ cuts F A) (hg : ∀ B, g B ≤ if Transient B then c * y ^ (symmDiff E B).card else 0) :
    T g A ≤ c * (κ m * y ^ (symmDiff E A).card) := by
  have h1 : g ≤ c • (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0) := by
    intro B
    have h := hg B
    change g B ≤ c * (if Transient B then y ^ (symmDiff E B).card else 0)
    by_cases hB : Transient B
    · rw [ite_eq_left hB] at h ⊢
      exact h
    · rw [ite_eq_right hB] at h ⊢
      rw [mul_zero]
      exact h
  have h2 : T g A ≤ T (c • (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0)) A :=
    hT.1 h1 A
  have h3 : T (c • (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0)) A =
      c * T (fun B : Finset (Fin n) => if Transient B then y ^ (symmDiff E B).card else 0) A :=
    congrFun (hsmul c _) A
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (hT.2 E A m hm hA hcut) hc)

/-- Walks on which every set has at least `m` cuts, compared with a fixed set `E`. -/
theorem guarded_le_anchor {y M : ℝ} {κ : ℕ → ℝ} (hy : 0 ≤ y) (hκ : ∀ m, 0 ≤ κ m) (hT : StepBound F y κ T)
    (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f) (hm : 1 ≤ m) (hM : 0 ≤ M) (E : Finset (Fin n))
    (hf : ∀ B, Transient B → f B ≤ M * y ^ (symmDiff E B).card) (j : ℕ) :
    ∀ B, guarded F m T f j B ≤ if Transient B then M * κ m ^ j * y ^ (symmDiff E B).card else 0 := by
  have hpos : ∀ (j : ℕ) (B : Finset (Fin n)),
      0 ≤ if Transient B then M * κ m ^ j * y ^ (symmDiff E B).card else 0 := by
    intro j B
    by_cases hB : Transient B
    · rw [ite_eq_left hB]
      exact mul_nonneg (mul_nonneg hM (pow_nonneg (hκ m) j)) (pow_nonneg hy _)
    · exact le_of_eq (ite_eq_right hB).symm
  induction j with
  | zero =>
    intro B
    by_cases h : Transient B ∧ m ≤ cuts F B
    · have h1 : M * κ m ^ 0 * y ^ (symmDiff E B).card = M * y ^ (symmDiff E B).card := by
        rw [pow_zero, mul_one]
      rw [guarded_zero_of h, ite_eq_left h.1, h1]
      exact hf B h.1
    · rw [guarded_of_not h 0]
      exact hpos 0 B
  | succ j ih =>
    intro B
    by_cases h : Transient B ∧ m ≤ cuts F B
    · rw [guarded_succ_of h j, ite_eq_left h.1]
      have h1 : T (guarded F m T f j) B ≤ M * κ m ^ j * (κ m * y ^ (symmDiff E B).card) :=
        step_le hT hsmul (mul_nonneg hM (pow_nonneg (hκ m) j)) hm h.1 h.2 ih
      have h2 : M * κ m ^ j * (κ m * y ^ (symmDiff E B).card) =
          M * κ m ^ (j + 1) * y ^ (symmDiff E B).card := by ring
      exact h1.trans (le_of_eq h2)
    · rw [guarded_of_not h (j + 1)]
      exact hpos (j + 1) B

/-- Walks whose smallest number of cuts is `m`. -/
theorem guarded_sub_le {y K R : ℝ} {κ : ℕ → ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hκ : ∀ m, 0 ≤ κ m)
    (hadd : ∀ f g, T (f + g) = T f + T g) (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    (hT : StepBound F y κ T) (hT1 : StepBound F 1 κ T)
    (hf : ∀ E B, Transient B → f B ≤ K * R ^ cuts F E * y ^ (symmDiff E B).card) (hm : 1 ≤ m) (j : ℕ) :
    ∀ B, guarded F m T f j B - guarded F (m + 1) T f j B ≤ if Transient B then K * R ^ m * κ m ^ j else 0 := by
  have hpos : ∀ j : ℕ, 0 ≤ K * R ^ m * κ m ^ j := fun j =>
    mul_nonneg (mul_nonneg hK (pow_nonneg hR m)) (pow_nonneg (hκ m) j)
  -- a set with exactly `m` cuts
  have heq : ∀ (j : ℕ) (B : Finset (Fin n)), Transient B → cuts F B = m →
      guarded F m T f j B - guarded F (m + 1) T f j B ≤ K * R ^ m * κ m ^ j := by
    intro j B hB hcut
    have h1 : guarded F (m + 1) T f j B = 0 := guarded_of_not (fun h => by have h2 := h.2; omega) j
    have hf' : ∀ B', Transient B' → f B' ≤ K * R ^ m * y ^ (symmDiff B B').card := by
      intro B' hB'
      have h := hf B B' hB'
      rw [hcut] at h
      exact h
    have h2 := guarded_le_anchor hy hκ hT hsmul hm (mul_nonneg hK (pow_nonneg hR m)) B hf' j B
    have h3 : (symmDiff B B).card = 0 := by rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
    rw [ite_eq_left hB, h3, pow_zero, mul_one] at h2
    rw [h1, sub_zero]
    exact h2
  -- a set with fewer cuts, or a set that is not transient
  have hnot : ∀ (j : ℕ) (B : Finset (Fin n)), ¬(Transient B ∧ m ≤ cuts F B) →
      guarded F m T f j B - guarded F (m + 1) T f j B = 0 := by
    intro j B h
    have h1 : ¬(Transient B ∧ m + 1 ≤ cuts F B) := fun h' => h ⟨h'.1, (Nat.le_succ m).trans h'.2⟩
    rw [guarded_of_not h j, guarded_of_not h1 j, sub_zero]
  have hrhs : ∀ (j : ℕ) (B : Finset (Fin n)), 0 ≤ if Transient B then K * R ^ m * κ m ^ j else 0 := by
    intro j B
    by_cases hB : Transient B
    · rw [ite_eq_left hB]
      exact hpos j
    · exact le_of_eq (ite_eq_right hB).symm
  induction j with
  | zero =>
    intro B
    by_cases h : Transient B ∧ m ≤ cuts F B
    · by_cases h1 : Transient B ∧ m + 1 ≤ cuts F B
      · rw [guarded_zero_of h, guarded_zero_of h1, sub_self]
        exact hrhs 0 B
      · have hcut : cuts F B = m := by
          have h2 : ¬m + 1 ≤ cuts F B := fun h' => h1 ⟨h.1, h'⟩
          have h3 := h.2
          omega
        rw [ite_eq_left h.1]
        exact heq 0 B h.1 hcut
    · rw [hnot 0 B h]
      exact hrhs 0 B
  | succ j ih =>
    intro B
    by_cases h : Transient B ∧ m ≤ cuts F B
    · by_cases h1 : Transient B ∧ m + 1 ≤ cuts F B
      · have hsub : T (guarded F m T f j) = T (guarded F m T f j - guarded F (m + 1) T f j) +
            T (guarded F (m + 1) T f j) := by
          have h2 := hadd (guarded F m T f j - guarded F (m + 1) T f j) (guarded F (m + 1) T f j)
          rw [sub_add_cancel] at h2
          exact h2
        have hsubB : T (guarded F m T f j) B = T (guarded F m T f j - guarded F (m + 1) T f j) B +
            T (guarded F (m + 1) T f j) B := congrFun hsub B
        have hg : ∀ B', (guarded F m T f j - guarded F (m + 1) T f j) B' ≤
            if Transient B' then K * R ^ m * κ m ^ j * (1 : ℝ) ^ (symmDiff B B').card else 0 := by
          intro B'
          have h2 : guarded F m T f j B' - guarded F (m + 1) T f j B' ≤
              if Transient B' then K * R ^ m * κ m ^ j else 0 := ih B'
          rw [one_pow, mul_one]
          exact h2
        have h3 := step_le hT1 hsmul (hpos j) hm h.1 h.2 hg
        rw [one_pow, mul_one] at h3
        rw [guarded_succ_of h j, guarded_succ_of h1 j, hsubB, add_sub_cancel_right, ite_eq_left h.1]
        have h4 : K * R ^ m * κ m ^ j * κ m = K * R ^ m * κ m ^ (j + 1) := by ring
        exact h3.trans (le_of_eq h4)
      · have hcut : cuts F B = m := by
          have h2 : ¬m + 1 ≤ cuts F B := fun h' => h1 ⟨h.1, h'⟩
          have h3 := h.2
          omega
        rw [ite_eq_left h.1]
        exact heq (j + 1) B h.1 hcut
    · rw [hnot (j + 1) B h]
      exact hrhs (j + 1) B

/-- Every transient set has a cut, so all walks are counted for `m = 1`. -/
theorem iterate_eq_guarded (hF : IsOrder F)
    (habs : ∀ f : Finset (Fin n) → ℝ, f ∅ = 0 → f univ = 0 → T f ∅ = 0 ∧ T f univ = 0) (hemp : f ∅ = 0)
    (huniv : f univ = 0) (j : ℕ) : T^[j] f = guarded F 1 T f j := by
  induction j with
  | zero =>
    funext B
    change f B = guarded F 1 T f 0 B
    by_cases hB : Transient B
    · exact (guarded_zero_of (T := T) (f := f) ⟨hB, one_le_cuts hF hB⟩).symm
    · rw [guarded_of_not (fun h => hB h.1) 0]
      rcases eq_of_not_transient hB with h | h
      · rw [h]
        exact hemp
      · rw [h]
        exact huniv
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext B
    by_cases hB : Transient B
    · exact (guarded_succ_of (T := T) (f := f) ⟨hB, one_le_cuts hF hB⟩ j).symm
    · rw [guarded_of_not (fun h => hB h.1) (j + 1)]
      have h0 : guarded F 1 T f j ∅ = 0 := guarded_of_not (fun h => not_transient_empty h.1) j
      have h1 : guarded F 1 T f j univ = 0 := guarded_of_not (fun h => not_transient_univ h.1) j
      have h2 := habs (guarded F 1 T f j) h0 h1
      rcases eq_of_not_transient hB with h | h
      · rw [h]
        exact h2.1
      · rw [h]
        exact h2.2

end Walks

open Walks in
/-- **Repeated steps.** A number `k` of steps that beats `R` at every number of cuts removes the cost of the cuts. -/
theorem iterate_le (F : List (Fin n)) (hF : IsOrder F) {y K R : ℝ} {κ : ℕ → ℝ} (hy : 1 ≤ y) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hκ0 : ∀ m, 0 ≤ κ m) (hκ1 : ∀ m, κ m ≤ 1) {T : (Finset (Fin n) → ℝ) → Finset (Fin n) → ℝ}
    (hadd : ∀ f g, T (f + g) = T f + T g) (hsmul : ∀ (c : ℝ) f, T (c • f) = c • T f)
    (hT : StepBound F y κ T) (hT1 : StepBound F 1 κ T)
    (habs : ∀ f : Finset (Fin n) → ℝ, f ∅ = 0 → f univ = 0 → T f ∅ = 0 ∧ T f univ = 0)
    {f : Finset (Fin n) → ℝ} (h0 : ∀ B, 0 ≤ f B) (hemp : f ∅ = 0) (huniv : f univ = 0)
    (hf : ∀ E B, Transient B → f B ≤ K * R ^ cuts F E * y ^ (symmDiff E B).card)
    {k : ℕ} (hk : ∀ m, 1 ≤ m → R ^ m * κ m ^ k ≤ (1 / 2) ^ m) (A : Finset (Fin n)) : T^[k] f A ≤ K := by
  -- `f ≥ 0` and `κ ≤ 1` hold in the application, but the proof does not need them
  have _ := h0
  have _ := hκ1
  have e : T^[k] f A = guarded F 1 T f k A := congrFun (iterate_eq_guarded hF habs hemp huniv k) A
  rw [e]
  by_cases hA : Transient A
  · have hy0 : 0 ≤ y := zero_le_one.trans hy
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    have tele : ∀ N : ℕ, guarded F 1 T f k A - guarded F (N + 1) T f k A ≤ K * (1 - (1 / 2) ^ N) := by
      intro N
      induction N with
      | zero =>
        have h1 : guarded F 1 T f k A - guarded F (0 + 1) T f k A = 0 := sub_self _
        have h2 : K * (1 - (1 / 2 : ℝ) ^ 0) = 0 := by rw [pow_zero, sub_self, mul_zero]
        exact le_of_eq (h1.trans h2.symm)
      | succ N ih =>
        have hN : 1 ≤ N + 1 := Nat.le_add_left 1 N
        have h1 := guarded_sub_le hy0 hK hR0 hκ0 hadd hsmul hT hT1 hf hN k A
        rw [ite_eq_left hA] at h1
        have h2 : K * (R ^ (N + 1) * κ (N + 1) ^ k) ≤ K * (1 / 2) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (hk (N + 1) hN) hK
        have h3 : guarded F (N + 1) T f k A - guarded F (N + 1 + 1) T f k A ≤ K * (1 / 2) ^ (N + 1) := by
          refine le_trans h1 (le_trans (le_of_eq ?_) h2)
          ring
        have h4 : K * (1 - (1 / 2 : ℝ) ^ (N + 1)) = K * (1 - (1 / 2) ^ N) + K * (1 / 2) ^ (N + 1) := by ring
        rw [h4]
        linarith only [ih, h3]
    have h1 := tele F.length
    have h2 : guarded F (F.length + 1) T f k A = 0 :=
      guarded_of_not (fun h => by have h3 := h.2; have h4 := cuts_le_length A F; omega) k
    have h3 : 0 ≤ K * (1 / 2 : ℝ) ^ F.length := mul_nonneg hK (pow_nonneg (by norm_num) _)
    have h4 : K * (1 - (1 / 2 : ℝ) ^ F.length) = K - K * (1 / 2) ^ F.length := by ring
    rw [h2, sub_zero, h4] at h1
    linarith only [h1, h3]
  · rw [guarded_of_not (fun h => hA h.1) k]
    exact hK

end BlockEquilibration.Collision

end
