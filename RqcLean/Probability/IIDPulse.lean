import RqcLean.Probability.IIDTail

/-!
# Generic facts on i.i.d. words used for seeding through a path

Tools for `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Main.lean` (`Notes/13_12_tree_upper_bound_proof.tex`, Lemma
9 and Section 10, item "Seeding through a path"), stated for i.i.d. words `Fin T → α` with letter law `π`
(`Rqc.wordEx`, `Rqc.wordProb` of `RqcLean/Probability/IIDWord.lean`).

## Main definitions (namespace `Rqc`)

* `seedHitIdx P ω`: one plus the first index `t < T` with `P t ω`, or `T` if there is none.
* `pulseStep A B M`: the automaton on `Option ℕ` that, in state `some k` with `k < M`, moves to `some (k + 1)` on a
  letter of `A k`, dies (`none`) on a letter of `B k` and stays otherwise; the states `some k` with `M ≤ k` and
  `none` are absorbing. `pulseProb π A B M k T`: the probability that it is in `some M` after a word of length `T`
  started from `some k`. `pulseStageF a c R = ∑_{i < R} a c ^ i`.

## Main results

* `seed_wordEx_sq_le` (second-moment bound, Cauchy–Schwarz):
  `(E F) ^ 2 ≤ E (F ^ 2) · P (F ≠ 0)`.
* `seed_wordEx_letterCount_sq`: `E (count of letters in A) ^ 2 = a T + a ^ 2 T (T - 1)` with `a = π A`.
* `seedHitIdx_le`, `hitIdx_stop`, `exists_hit_stop`: if `P t` depends only on the letters at positions `≤ t`,
  `seedHitIdx P` is a stopping index and the event that a hit exists is decided by the letters before it
  (the hypotheses of `Rqc.wordEx_stopping`); `seed_hit_of_hitIdx`: the hit at `seedHitIdx P ω - 1`.
* `pulseProb_succ` (one letter), `pulseProb_mono`, `pulseProb_stage` (one stage:
  `pulseStageF a c R · pulseProb (k + 1) T ≤ pulseProb k (T + R)`), `pulseProb_chain` (all stages:
  `∏_{i ∈ [k, M)} pulseStageF (a i) (c i) R ≤ pulseProb k ((M - k) R)`), `pulseStageF_eq`
  (`pulseStageF a (1 - a - b) R = a / (a + b) · (1 - (1 - a - b) ^ R)`).
-/

open Finset

noncomputable section

namespace Rqc

variable {α : Type*} [Fintype α] {π : α → ℝ}

/-! ## Second moment -/

theorem seed_indicator_one_sq {β : Type*} (S : Set β) (x : β) :
    (S.indicator (fun _ => (1 : ℝ)) x) ^ 2 = S.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]; norm_num

/-- **Second-moment bound** (Cauchy–Schwarz): `(E F) ^ 2 ≤ E (F ^ 2) · P (F ≠ 0)`. -/
theorem seed_wordEx_sq_le (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} (F : (Fin T → α) → ℝ) :
    wordEx π T F ^ 2 ≤ wordEx π T (fun ω => F ω ^ 2) * wordProb π T {ω | F ω ≠ 0} := by
  have h1 : wordEx π T F = ∑ ω, (Real.sqrt (wordW π ω) * F ω) *
      (Real.sqrt (wordW π ω) * ({ω | F ω ≠ 0} : Set (Fin T → α)).indicator (fun _ => (1 : ℝ)) ω) := by
    unfold wordEx
    refine sum_congr rfl fun ω _ => ?_
    have hs : Real.sqrt (wordW π ω) * Real.sqrt (wordW π ω) = wordW π ω :=
      Real.mul_self_sqrt (wordW_nonneg hπ0 ω)
    by_cases h : F ω = 0
    · simp [h]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | F ω ≠ 0} from h)]
      calc wordW π ω * F ω = (Real.sqrt (wordW π ω) * Real.sqrt (wordW π ω)) * F ω := by rw [hs]
        _ = _ := by ring
  have h2 : wordEx π T (fun ω => F ω ^ 2) = ∑ ω, (Real.sqrt (wordW π ω) * F ω) ^ 2 := by
    unfold wordEx
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (wordW_nonneg hπ0 ω)]
  have h3 : wordProb π T {ω | F ω ≠ 0} = ∑ ω, (Real.sqrt (wordW π ω) *
      ({ω | F ω ≠ 0} : Set (Fin T → α)).indicator (fun _ => (1 : ℝ)) ω) ^ 2 := by
    unfold wordProb wordEx
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (wordW_nonneg hπ0 ω), seed_indicator_one_sq]
  rw [h1, h2, h3]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

/-- **Second moment of a letter count.** -/
theorem seed_wordEx_letterCount_sq [DecidableEq α] (hπ1 : ∑ x, π x = 1) (A : Finset α) (T : ℕ) :
    wordEx π T (fun ω => (letterCount A ω : ℝ) ^ 2) =
      (∑ x ∈ A, π x) * T + (∑ x ∈ A, π x) ^ 2 * T * (T - 1) := by
  induction T with
  | zero =>
    have h : ∀ ω : Fin 0 → α, (letterCount A ω : ℝ) ^ 2 = 0 := fun ω => by simp [letterCount_eq_sum]
    simp only [h, wordEx_const hπ1]
    simp
  | succ T ih =>
    rw [wordEx_succ]
    have hx : ∀ x, π x * wordEx π T (fun ω => (letterCount A (Fin.cons x ω : Fin (T + 1) → α) : ℝ) ^ 2) =
        π x * (if x ∈ A then 1 + 2 * ((∑ x ∈ A, π x) * T) else 0) +
          π x * ((∑ x ∈ A, π x) * T + (∑ x ∈ A, π x) ^ 2 * T * (T - 1)) := by
      intro x
      simp only [letterCount_cons]
      have hp : ∀ ω : Fin T → α, ((if x ∈ A then (1 : ℝ) else 0) + letterCount A ω) ^ 2 =
          (if x ∈ A then (1 : ℝ) else 0) + ((2 * if x ∈ A then (1 : ℝ) else 0) * (letterCount A ω : ℝ) +
            (letterCount A ω : ℝ) ^ 2) := by
        intro ω
        split_ifs <;> ring
      simp only [hp]
      rw [wordEx_add, wordEx_const hπ1, wordEx_add, wordEx_const_mul, wordEx_letterCount hπ1, ih]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1,
      sum_mul_ite_mem hπ1]
    push_cast
    ring

/-! ## First hits -/

section Hit

variable {β : Type*}

open Classical in
/-- One plus the first index `t < T` with `P t ω`; `T` if there is none. -/
def seedHitIdx {T : ℕ} (P : ℕ → (Fin T → β) → Prop) (ω : Fin T → β) : ℕ :=
  if h : ∃ t, t < T ∧ P t ω then Nat.find h + 1 else T

theorem seedHitIdx_le {T : ℕ} (P : ℕ → (Fin T → β) → Prop) (ω : Fin T → β) : seedHitIdx P ω ≤ T := by
  classical
  unfold seedHitIdx
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- On a hit, `seedHitIdx` is one plus the first hit. -/
theorem seed_hit_of_hitIdx {T : ℕ} (P : ℕ → (Fin T → β) → Prop) (ω : Fin T → β) (h : ∃ t, t < T ∧ P t ω) :
    ∃ t, t < T ∧ P t ω ∧ seedHitIdx P ω = t + 1 := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  unfold seedHitIdx
  rw [dite_eq_left h]

/-- **`seedHitIdx` is a stopping index**, and whether a hit exists is decided by the letters before it, when
`P t` depends only on the letters at positions `≤ t`. -/
theorem seedHitIdx_stop {T : ℕ} (P : ℕ → (Fin T → β) → Prop)
    (hP : ∀ t ω ω', (∀ s : Fin T, (s : ℕ) ≤ t → ω s = ω' s) → (P t ω ↔ P t ω'))
    (ω ω' : Fin T → β) (hω : ∀ s : Fin T, (s : ℕ) < seedHitIdx P ω → ω s = ω' s) :
    seedHitIdx P ω' = seedHitIdx P ω ∧ ((∃ t, t < T ∧ P t ω') ↔ (∃ t, t < T ∧ P t ω)) := by
  classical
  by_cases h : ∃ t, t < T ∧ P t ω
  · have hτ : seedHitIdx P ω = Nat.find h + 1 := by unfold seedHitIdx; rw [dite_eq_left h]
    have hiff : ∀ t, t ≤ Nat.find h → (P t ω ↔ P t ω') := fun t ht =>
      hP t ω ω' fun s hs => hω s (by rw [hτ]; omega)
    have h' : ∃ t, t < T ∧ P t ω' :=
      ⟨Nat.find h, (Nat.find_spec h).1, (hiff _ le_rfl).1 (Nat.find_spec h).2⟩
    have hfind : Nat.find h' = Nat.find h := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨(Nat.find_spec h).1, (hiff _ le_rfl).1 (Nat.find_spec h).2⟩, fun t ht hc => ?_⟩
      exact Nat.find_min h ht ⟨hc.1, (hiff t ht.le).2 hc.2⟩
    refine ⟨?_, ⟨fun _ => h, fun _ => h'⟩⟩
    unfold seedHitIdx
    rw [dite_eq_left h', dite_eq_left h, hfind]
  · have hτ : seedHitIdx P ω = T := by unfold seedHitIdx; rw [dite_eq_right h]
    have he : ω = ω' := funext fun s => hω s (by rw [hτ]; exact s.2)
    subst he
    exact ⟨rfl, Iff.rfl⟩

end Hit

/-! ## The pulse automaton -/

section Pulse

variable [DecidableEq α]

/-- The pulse automaton: in state `some k`, `k < M`, a letter of `A k` moves to `some (k + 1)`, a letter of
`B k` kills (`none`), any other letter keeps `some k`; `none` and the `some k` with `M ≤ k` are absorbing. -/
def pulseStep (A B : ℕ → Finset α) (M : ℕ) : Option ℕ → α → Option ℕ
  | none, _ => none
  | some k, x => if M ≤ k then some k else if x ∈ A k then some (k + 1) else if x ∈ B k then none else some k

omit [Fintype α] in
theorem pulseStep_of_lt (A B : ℕ → Finset α) {M k : ℕ} (hk : k < M) (x : α) :
    pulseStep A B M (some k) x = if x ∈ A k then some (k + 1) else if x ∈ B k then none else some k := by
  simp only [pulseStep, ite_eq_right (not_le.2 hk)]

omit [Fintype α] in
theorem wordRun_pulseStep_none (A B : ℕ → Finset α) (M : ℕ) {T : ℕ} (ω : Fin T → α) :
    wordRun (pulseStep A B M) none ω = none := by
  induction T with
  | zero => rfl
  | succ T ih => rw [wordRun_succ]; exact ih _

omit [Fintype α] in
theorem wordRun_pulseStep_done (A B : ℕ → Finset α) {M k : ℕ} (hk : M ≤ k) {T : ℕ} (ω : Fin T → α) :
    wordRun (pulseStep A B M) (some k) ω = some k := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [wordRun_succ]
    have h : pulseStep A B M (some k) (ω 0) = some k := by simp only [pulseStep, ite_eq_left hk]
    rw [h]
    exact ih _

/-- The probability that the pulse automaton started from `some k` is in `some M` after `T` letters. -/
def pulseProb (π : α → ℝ) (A B : ℕ → Finset α) (M k T : ℕ) : ℝ :=
  wordProb π T {ω | wordRun (pulseStep A B M) (some k) ω = some M}

theorem pulseProb_nonneg (hπ0 : ∀ x, 0 ≤ π x) (A B : ℕ → Finset α) (M k T : ℕ) :
    0 ≤ pulseProb π A B M k T :=
  wordProb_nonneg hπ0 _

theorem pulseProb_self (hπ1 : ∑ x, π x = 1) (A B : ℕ → Finset α) (M T : ℕ) : pulseProb π A B M M T = 1 := by
  have hset : {ω : Fin T → α | wordRun (pulseStep A B M) (some M) ω = some M} = Set.univ := by
    ext ω
    simp [wordRun_pulseStep_done A B (le_refl M) ω]
  unfold pulseProb
  rw [hset, wordProb, Set.indicator_univ]
  exact wordEx_const hπ1 T 1

theorem pulseProb_of_lt (A B : ℕ → Finset α) {M k : ℕ} (hk : M < k) (T : ℕ) : pulseProb π A B M k T = 0 := by
  have hset : {ω : Fin T → α | wordRun (pulseStep A B M) (some k) ω = some M} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [wordRun_pulseStep_done A B hk.le ω]
    intro h
    exact absurd (Option.some_injective _ h) (by omega)
  unfold pulseProb
  rw [hset, wordProb_empty]

theorem pulseProb_zero (A B : ℕ → Finset α) {M k : ℕ} (hk : k < M) : pulseProb π A B M k 0 = 0 := by
  have hset : {ω : Fin 0 → α | wordRun (pulseStep A B M) (some k) ω = some M} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [wordRun_zero]
    intro h
    exact absurd (Option.some_injective _ h) (by omega)
  unfold pulseProb
  rw [hset, wordProb_empty]

/-- **One letter.** For `k < M` and disjoint `A k`, `B k` of masses `a`, `b`:
`pulseProb k (T + 1) = a · pulseProb (k + 1) T + (1 - a - b) · pulseProb k T`. -/
theorem pulseProb_succ (hπ1 : ∑ x, π x = 1) (A B : ℕ → Finset α) {M k : ℕ} (hk : k < M)
    (hAB : Disjoint (A k) (B k)) (T : ℕ) :
    pulseProb π A B M k (T + 1) = (∑ x ∈ A k, π x) * pulseProb π A B M (k + 1) T +
      (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) * pulseProb π A B M k T := by
  have hstep : ∀ x, wordProb π T {ω | (Fin.cons x ω : Fin (T + 1) → α) ∈
      {ω | wordRun (pulseStep A B M) (some k) ω = some M}} =
        if x ∈ A k then pulseProb π A B M (k + 1) T else if x ∈ B k then 0 else pulseProb π A B M k T := by
    intro x
    have hc : ∀ ω : Fin T → α, wordRun (pulseStep A B M) (some k) (Fin.cons x ω : Fin (T + 1) → α) =
        wordRun (pulseStep A B M) (pulseStep A B M (some k) x) ω := fun ω => wordRun_cons _ _ _ _
    simp only [Set.mem_ofPred_eq, hc, pulseStep_of_lt A B hk x]
    by_cases hA : x ∈ A k
    · simp only [ite_eq_left hA]
      rfl
    · by_cases hB : x ∈ B k
      · simp only [ite_eq_right hA, ite_eq_left hB, wordRun_pulseStep_none]
        have : {ω : Fin T → α | (none : Option ℕ) = some M} = ∅ := by ext ω; simp
        rw [this, wordProb_empty]
      · simp only [ite_eq_right hA, ite_eq_right hB]
        rfl
  set p1 := pulseProb π A B M (k + 1) T
  set p0 := pulseProb π A B M k T
  have hpt : ∀ x, π x * (if x ∈ A k then p1 else if x ∈ B k then 0 else p0) =
      (if x ∈ A k then π x else 0) * p1 +
        p0 * (π x - (if x ∈ A k then π x else 0) - (if x ∈ B k then π x else 0)) := by
    intro x
    by_cases hA : x ∈ A k
    · have hB : x ∉ B k := Finset.disjoint_left.mp hAB hA
      simp only [ite_eq_left hA, ite_eq_right hB]
      ring
    · by_cases hB : x ∈ B k
      · simp only [ite_eq_right hA, ite_eq_left hB]
        ring
      · simp only [ite_eq_right hA, ite_eq_right hB]
        ring
  unfold pulseProb
  rw [wordProb_succ]
  simp only [hstep]
  rw [Finset.sum_congr rfl fun x _ => hpt x, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    sum_sub_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, hπ1]
  ring

theorem pulse_mass_add_le_one (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) {A B : Finset α} (hAB : Disjoint A B) :
    ∑ x ∈ A, π x + ∑ x ∈ B, π x ≤ 1 := by
  rw [← sum_union hAB]
  exact sum_mem_le_one hπ0 hπ1 _

theorem pulseProb_mono_succ (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A B : ℕ → Finset α) (M : ℕ)
    (hAB : ∀ k, Disjoint (A k) (B k)) (T : ℕ) :
    ∀ k, pulseProb π A B M k T ≤ pulseProb π A B M k (T + 1) := by
  induction T with
  | zero =>
    intro k
    rcases lt_trichotomy k M with hk | rfl | hk
    · rw [pulseProb_zero A B hk]
      exact pulseProb_nonneg hπ0 A B M k 1
    · rw [pulseProb_self hπ1, pulseProb_self hπ1]
    · rw [pulseProb_of_lt A B hk, pulseProb_of_lt A B hk]
  | succ T ih =>
    intro k
    rcases lt_trichotomy k M with hk | rfl | hk
    · rw [pulseProb_succ hπ1 A B hk (hAB k) T, pulseProb_succ hπ1 A B hk (hAB k) (T + 1)]
      have ha : 0 ≤ ∑ x ∈ A k, π x := sum_nonneg fun x _ => hπ0 x
      have hc : 0 ≤ 1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x := by
        linarith [pulse_mass_add_le_one hπ0 hπ1 (hAB k)]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (k + 1)) ha) (mul_le_mul_of_nonneg_left (ih k) hc)
    · rw [pulseProb_self hπ1, pulseProb_self hπ1]
    · rw [pulseProb_of_lt A B hk, pulseProb_of_lt A B hk]

theorem pulseProb_mono (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A B : ℕ → Finset α) (M : ℕ)
    (hAB : ∀ k, Disjoint (A k) (B k)) (k : ℕ) {T T' : ℕ} (hT : T ≤ T') :
    pulseProb π A B M k T ≤ pulseProb π A B M k T' :=
  monotone_nat_of_le_succ (fun T => pulseProb_mono_succ hπ0 hπ1 A B M hAB T k) hT

/-- `∑_{i < R} a c ^ i`: the probability that, among `R` letters, a letter of mass `a` comes before any letter of
the other kind and within the `R` letters, when `c = 1 - a - b`. -/
def pulseStageF (a c : ℝ) (R : ℕ) : ℝ := ∑ i ∈ range R, a * c ^ i

theorem pulseStageF_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (R : ℕ) : 0 ≤ pulseStageF a c R :=
  sum_nonneg fun i _ => mul_nonneg ha (pow_nonneg hc i)

theorem pulseStageF_succ (a c : ℝ) (R : ℕ) : pulseStageF a c (R + 1) = a + c * pulseStageF a c R := by
  unfold pulseStageF
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem pulseStageF_eq {a b : ℝ} (hab : 0 < a + b) (R : ℕ) :
    pulseStageF a (1 - a - b) R = a / (a + b) * (1 - (1 - a - b) ^ R) := by
  unfold pulseStageF
  rw [← mul_sum]
  have hg := geom_sum_mul (1 - a - b) R
  have hne : a + b ≠ 0 := hab.ne'
  have hs : ∑ i ∈ range R, (1 - a - b) ^ i = (1 - (1 - a - b) ^ R) / (a + b) := by
    rw [eq_div_iff hne]
    linear_combination -hg
  rw [hs]
  field_simp

/-- **One stage.** `pulseStageF a c R · pulseProb (k + 1) T ≤ pulseProb k (T + R)` with `a = π (A k)`,
`c = 1 - π (A k) - π (B k)`. -/
theorem pulseProb_stage (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A B : ℕ → Finset α) {M k : ℕ}
    (hk : k < M) (hAB : ∀ k, Disjoint (A k) (B k)) (T R : ℕ) :
    pulseStageF (∑ x ∈ A k, π x) (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) R * pulseProb π A B M (k + 1) T ≤
      pulseProb π A B M k (T + R) := by
  have ha : 0 ≤ ∑ x ∈ A k, π x := sum_nonneg fun x _ => hπ0 x
  have hc : 0 ≤ 1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x := by linarith [pulse_mass_add_le_one hπ0 hπ1 (hAB k)]
  have hp1 : 0 ≤ pulseProb π A B M (k + 1) T := pulseProb_nonneg hπ0 A B M _ T
  induction R with
  | zero =>
    simp only [pulseStageF, range_zero, sum_empty, zero_mul]
    exact pulseProb_nonneg hπ0 A B M k _
  | succ R ih =>
    rw [show T + (R + 1) = (T + R) + 1 from rfl, pulseProb_succ hπ1 A B hk (hAB k) (T + R), pulseStageF_succ]
    have hm := pulseProb_mono hπ0 hπ1 A B M hAB (k + 1) (Nat.le_add_right T R)
    calc ((∑ x ∈ A k, π x) + (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) *
          pulseStageF (∑ x ∈ A k, π x) (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) R) * pulseProb π A B M (k + 1) T
        = (∑ x ∈ A k, π x) * pulseProb π A B M (k + 1) T + (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) *
          (pulseStageF (∑ x ∈ A k, π x) (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) R *
            pulseProb π A B M (k + 1) T) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hm ha) (mul_le_mul_of_nonneg_left ih hc)

/-- **All stages.** For `k + j = M`:
`∏_{i ∈ [k, M)} pulseStageF (π (A i)) (1 - π (A i) - π (B i)) R ≤ pulseProb k (j R)`. -/
theorem pulseProb_chain (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A B : ℕ → Finset α) (M : ℕ)
    (hAB : ∀ k, Disjoint (A k) (B k)) (R : ℕ) :
    ∀ j k, k + j = M →
      ∏ i ∈ Ico k M, pulseStageF (∑ x ∈ A i, π x) (1 - ∑ x ∈ A i, π x - ∑ x ∈ B i, π x) R ≤
        pulseProb π A B M k (j * R) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    have hkM : k = M := by omega
    subst hkM
    rw [Ico_self, prod_empty, pulseProb_self hπ1]
  | succ j ih =>
    intro k hk
    have hkM : k < M := by omega
    have ha : 0 ≤ ∑ x ∈ A k, π x := sum_nonneg fun x _ => hπ0 x
    have hc : 0 ≤ 1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x := by linarith [pulse_mass_add_le_one hπ0 hπ1 (hAB k)]
    rw [prod_eq_prod_Ico_succ_bot hkM, Nat.succ_mul]
    calc _ ≤ pulseStageF (∑ x ∈ A k, π x) (1 - ∑ x ∈ A k, π x - ∑ x ∈ B k, π x) R *
          pulseProb π A B M (k + 1) (j * R) :=
        mul_le_mul_of_nonneg_left (ih (k + 1) (by omega)) (pulseStageF_nonneg ha hc R)
      _ ≤ _ := pulseProb_stage hπ0 hπ1 A B hkM hAB (j * R) R

end Pulse

end Rqc
