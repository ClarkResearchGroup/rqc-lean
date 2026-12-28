import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import RqcLean.Probability.IIDTail

/-!
# The path of the voter chain under random gates

* `path step s ω t`: the state of a chain driven by the word `ω` after `t` letters.
* `wordProb_ratio_le`: a maximal inequality for a multiplicative functional, uniform in the start and end times.
* `letterLaw`, `gateStep`: a letter is an edge with a coin; `notAbs_eq_wordProb` rewrites the probability that the
  annealed voter chain is not absorbed as a probability over words.
-/

open Finset Rqc

noncomputable section

namespace StrongDesign.SlowestGraph

section Chain

variable {S α : Type*} [Fintype α] (step : S → α → S)

/-- The state after the first `t` letters of `ω`, started from `s`. For `t > T` it is the final state. -/
def path : {T : ℕ} → S → (Fin T → α) → ℕ → S
  | 0, s, _, _ => s
  | _ + 1, s, _, 0 => s
  | _ + 1, s, ω, t + 1 => path (step s (ω 0)) (Fin.tail ω) t

omit [Fintype α] in
theorem path_zero {T : ℕ} (s : S) (ω : Fin T → α) : path step s ω 0 = s := by
  cases T <;> rfl

omit [Fintype α] in
theorem path_succ {T : ℕ} (s : S) (ω : Fin (T + 1) → α) (t : ℕ) :
    path step s ω (t + 1) = path step (step s (ω 0)) (Fin.tail ω) t := rfl

omit [Fintype α] in
theorem path_cons {T : ℕ} (s : S) (x : α) (ω : Fin T → α) (t : ℕ) :
    path step s (Fin.cons x ω : Fin (T + 1) → α) (t + 1) = path step (step s x) ω t := by
  rw [path_succ, Fin.cons_zero, Fin.tail_cons]

omit [Fintype α] in
theorem path_last {T : ℕ} (s : S) (ω : Fin T → α) : path step s ω T = wordRun step s ω := by
  induction T generalizing s with
  | zero => exact (path_zero step s ω).trans (wordRun_zero step s ω).symm
  | succ T ih =>
    calc path step s ω (T + 1) = path step (step s (ω 0)) (Fin.tail ω) T := path_succ step s ω T
      _ = wordRun step (step s (ω 0)) (Fin.tail ω) := ih _ _
      _ = wordRun step s ω := (wordRun_succ step s ω).symm

omit [Fintype α] in
theorem path_step {T : ℕ} (s : S) (ω : Fin T → α) (t : ℕ) (ht : t < T) :
    path step s ω (t + 1) = step (path step s ω t) (ω ⟨t, ht⟩) := by
  induction T generalizing s t with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ T ih =>
    cases t with
    | zero =>
      calc path step s ω (0 + 1) = path step (step s (ω 0)) (Fin.tail ω) 0 := path_succ step s ω 0
        _ = step s (ω 0) := path_zero step _ _
        _ = step (path step s ω 0) (ω ⟨0, ht⟩) := congrArg₂ step (path_zero step s ω).symm rfl
    | succ t =>
      calc path step s ω (t + 1 + 1) = path step (step s (ω 0)) (Fin.tail ω) (t + 1) := path_succ step s ω (t + 1)
        _ = step (path step (step s (ω 0)) (Fin.tail ω) t) (Fin.tail ω ⟨t, Nat.lt_of_succ_lt_succ ht⟩) :=
          ih _ _ t (Nat.lt_of_succ_lt_succ ht)
        _ = step (path step s ω (t + 1)) (ω ⟨t + 1, ht⟩) := congrArg₂ step (path_succ step s ω t).symm rfl

/-- A larger set of words has a larger probability. -/
private theorem wordProb_mono_subset {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} {A B : Set (Fin T → α)} (h : A ⊆ B) :
    wordProb π T A ≤ wordProb π T B :=
  wordEx_mono hπ0 fun ω => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω

/-- `(∏_{i < b} g(s_i)) f(s_b) ≥ M` for some `b ≤ T`, on the path from `s`. -/
private def ReachBy (f g : S → ℝ) (M : ℝ) {T : ℕ} (s : S) (ω : Fin T → α) : Prop :=
  ∃ b : ℕ, b ≤ T ∧ M ≤ (∏ i ∈ range b, g (path step s ω i)) * f (path step s ω b)

/-- The event of `wordProb_ratio_le`. -/
private def RatioAt (f g : S → ℝ) (M : ℝ) {T : ℕ} (s : S) (ω : Fin T → α) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
    M * f (path step s ω a) ≤ (∏ i ∈ Ico a b, g (path step s ω i)) * f (path step s ω b)

omit [Fintype α] in
/-- If the bound does not hold at time `0`, the first letter can be split off. -/
private theorem reachBy_cons {f g : S → ℝ} (hg : ∀ s, 0 < g s) {M : ℝ} {T : ℕ} {s : S} (hs : ¬ M ≤ f s) (x : α)
    (ω : Fin T → α) (h : ReachBy step f g M s (Fin.cons x ω : Fin (T + 1) → α)) :
    ReachBy step f g (M / g s) (step s x) ω := by
  obtain ⟨b, hb, h⟩ := h
  cases b with
  | zero =>
    rw [prod_range_zero, one_mul, path_zero] at h
    exact absurd h hs
  | succ b =>
    refine ⟨b, Nat.le_of_succ_le_succ hb, ?_⟩
    rw [prod_range_succ', path_zero] at h
    simp only [path_cons] at h
    rw [div_le_iff₀ (hg s)]
    calc M ≤ (∏ i ∈ range b, g (path step (step s x) ω i)) * g s * f (path step (step s x) ω b) := h
      _ = (∏ i ∈ range b, g (path step (step s x) ω i)) * f (path step (step s x) ω b) * g s := by ring

omit [Fintype α] in
/-- The start time is `0`, or the first letter can be split off. -/
private theorem ratioAt_succ {f g : S → ℝ} {M : ℝ} {T : ℕ} (s : S) (ω : Fin (T + 1) → α)
    (h : RatioAt step f g M s ω) :
    ReachBy step f g (M * f s) s ω ∨ RatioAt step f g M (step s (ω 0)) (Fin.tail ω) := by
  obtain ⟨a, b, hab, hb, h⟩ := h
  cases a with
  | zero =>
    refine Or.inl ⟨b, hb, ?_⟩
    rw [path_zero] at h
    rw [range_eq_Ico]
    exact h
  | succ a =>
    cases b with
    | zero => exact absurd hab (Nat.not_succ_le_zero a)
    | succ b =>
      refine Or.inr ⟨a, b, Nat.le_of_succ_le_succ hab, Nat.le_of_succ_le_succ hb, ?_⟩
      have hp : ∏ i ∈ Ico a b, g (path step s ω (i + 1)) = ∏ i ∈ Ico (a + 1) (b + 1), g (path step s ω i) :=
        prod_Ico_add' (fun i => g (path step s ω i)) a b 1
      rw [← hp] at h
      simp only [path_succ] at h
      exact h

/-- The maximal inequality for a fixed start time. -/
private theorem wordProb_reachBy_le {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) {f g : S → ℝ}
    (hf : ∀ s, 0 < f s) (hg : ∀ s, 0 < g s) (h : ∀ s, g s * ∑ x, π x * f (step s x) ≤ f s) (T : ℕ) (s : S) (M : ℝ)
    (hM : 0 < M) : wordProb π T {ω : Fin T → α | ReachBy step f g M s ω} ≤ f s / M := by
  induction T generalizing s M with
  | zero =>
    by_cases hs : M ≤ f s
    · exact (wordProb_le_one hπ0 hπ1 _).trans ((one_le_div hM).2 hs)
    · have he : {ω : Fin 0 → α | ReachBy step f g M s ω} ⊆ ∅ := by
        rintro ω ⟨b, hb, h'⟩
        have hb0 : b = 0 := Nat.le_zero.1 hb
        subst hb0
        rw [prod_range_zero, one_mul, path_zero] at h'
        exact absurd h' hs
      refine (wordProb_mono_subset hπ0 he).trans ?_
      rw [wordProb_empty]
      exact (div_pos (hf s) hM).le
  | succ T ih =>
    by_cases hs : M ≤ f s
    · exact (wordProb_le_one hπ0 hπ1 _).trans ((one_le_div hM).2 hs)
    · have hx : ∀ x, wordProb π T {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈
          {ω : Fin (T + 1) → α | ReachBy step f g M s ω}} ≤ f (step s x) / (M / g s) := by
        intro x
        have hsub : {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈
            {ω : Fin (T + 1) → α | ReachBy step f g M s ω}} ⊆
              {ω : Fin T → α | ReachBy step f g (M / g s) (step s x) ω} :=
          fun ω hω => reachBy_cons step hg hs x ω hω
        exact (wordProb_mono_subset hπ0 hsub).trans (ih (step s x) (M / g s) (div_pos hM (hg s)))
      rw [wordProb_succ]
      calc ∑ x, π x * wordProb π T {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈
            {ω : Fin (T + 1) → α | ReachBy step f g M s ω}}
          ≤ ∑ x, π x * (f (step s x) / (M / g s)) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hπ0 x)
        _ = (g s * ∑ x, π x * f (step s x)) / M := by
            rw [mul_sum, sum_div]
            refine sum_congr rfl fun x _ => ?_
            rw [div_div_eq_mul_div]
            ring
        _ ≤ f s / M := div_le_div_of_nonneg_right (h s) hM.le

/-- **Maximal inequality, uniform in both times.** Let `f, g > 0` with `g s * E f(step s ·) ≤ f s`. Then
`(∏_{a ≤ i < b} g(s_i)) f(s_b) ≥ M f(s_a)` for some `a ≤ b ≤ T` has probability at most `(T + 1) / M`. -/
theorem wordProb_ratio_le {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) {f g : S → ℝ}
    (hf : ∀ s, 0 < f s) (hg : ∀ s, 0 < g s) (h : ∀ s, g s * ∑ x, π x * f (step s x) ≤ f s) {M : ℝ} (hM : 0 < M)
    (T : ℕ) (s : S) :
    wordProb π T {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
      M * f (path step s ω a) ≤ (∏ i ∈ Ico a b, g (path step s ω i)) * f (path step s ω b)} ≤ (T + 1) / M := by
  have hreach : ∀ (T : ℕ) (s : S), wordProb π T {ω : Fin T → α | ReachBy step f g (M * f s) s ω} ≤ 1 / M := by
    intro T s
    calc wordProb π T {ω : Fin T → α | ReachBy step f g (M * f s) s ω}
        ≤ f s / (M * f s) := wordProb_reachBy_le step hπ0 hπ1 hf hg h T s (M * f s) (mul_pos hM (hf s))
      _ = 1 * f s / (M * f s) := by rw [one_mul]
      _ = 1 / M := mul_div_mul_right 1 M (hf s).ne'
  have main : ∀ (T : ℕ) (s : S), wordProb π T {ω : Fin T → α | RatioAt step f g M s ω} ≤ ((T : ℝ) + 1) / M := by
    intro T
    induction T with
    | zero =>
      intro s
      have hsub : {ω : Fin 0 → α | RatioAt step f g M s ω} ⊆
          {ω : Fin 0 → α | ReachBy step f g (M * f s) s ω} := by
        rintro ω ⟨a, b, hab, hb, h'⟩
        have hb0 : b = 0 := Nat.le_zero.1 hb
        subst hb0
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        refine ⟨0, le_rfl, ?_⟩
        rw [path_zero, Ico_self, prod_empty] at h'
        rw [path_zero, prod_range_zero]
        exact h'
      calc wordProb π 0 {ω : Fin 0 → α | RatioAt step f g M s ω}
          ≤ wordProb π 0 {ω : Fin 0 → α | ReachBy step f g (M * f s) s ω} := wordProb_mono_subset hπ0 hsub
        _ ≤ 1 / M := hreach 0 s
        _ = (((0 : ℕ) : ℝ) + 1) / M := by rw [Nat.cast_zero, zero_add]
    | succ T ih =>
      intro s
      have hsub : {ω : Fin (T + 1) → α | RatioAt step f g M s ω} ⊆
          {ω : Fin (T + 1) → α | ReachBy step f g (M * f s) s ω} ∪
            {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)} := by
        intro ω hω
        rcases ratioAt_succ step s ω hω with h' | h'
        · exact Set.mem_union_left _ h'
        · exact Set.mem_union_right _ h'
      have hx : ∀ x, wordProb π T {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈
          {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)}} ≤ ((T : ℝ) + 1) / M := by
        intro x
        have hxs : {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈
            {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)}} ⊆
              {ω : Fin T → α | RatioAt step f g M (step s x) ω} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons] at hω
          exact hω
        exact (wordProb_mono_subset hπ0 hxs).trans (ih (step s x))
      have h1 : wordProb π (T + 1) {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)} ≤
          ((T : ℝ) + 1) / M := by
        rw [wordProb_succ]
        calc ∑ x, π x * wordProb π T {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈
              {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)}}
            ≤ ∑ x, π x * (((T : ℝ) + 1) / M) :=
              sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hπ0 x)
          _ = ((T : ℝ) + 1) / M := by rw [← sum_mul, hπ1, one_mul]
      calc wordProb π (T + 1) {ω : Fin (T + 1) → α | RatioAt step f g M s ω}
          ≤ wordProb π (T + 1) ({ω : Fin (T + 1) → α | ReachBy step f g (M * f s) s ω} ∪
            {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)}) :=
            wordProb_mono_subset hπ0 hsub
        _ ≤ wordProb π (T + 1) {ω : Fin (T + 1) → α | ReachBy step f g (M * f s) s ω} +
            wordProb π (T + 1) {ω : Fin (T + 1) → α | RatioAt step f g M (step s (ω 0)) (Fin.tail ω)} :=
            wordProb_union_le hπ0 _ _
        _ ≤ 1 / M + ((T : ℝ) + 1) / M := add_le_add (hreach (T + 1) s) h1
        _ = (((T + 1 : ℕ) : ℝ) + 1) / M := by
            rw [← add_div]
            push_cast
            ring
  exact main T s

end Chain

variable {n : ℕ}

/-- The law of a random gate: the edge `e` with probability `w e` and an independent coin with parameter `coefP q`. -/
def letterLaw (q : ℕ) (w : Edge n → ℝ) (x : Edge n × Bool) : ℝ :=
  w x.1 * if x.2 then coefP q else 1 - coefP q

/-- One gate of the voter chain. -/
def gateStep (A : Finset (Fin n)) (x : Edge n × Bool) : Finset (Fin n) := Coins.step A x.1 x.2

private theorem letterLaw_true (q : ℕ) (w : Edge n → ℝ) (e : Edge n) : letterLaw q w (e, true) = w e * coefP q := by
  simp [letterLaw]

private theorem letterLaw_false (q : ℕ) (w : Edge n → ℝ) (e : Edge n) :
    letterLaw q w (e, false) = w e * (1 - coefP q) := by
  simp [letterLaw]

theorem letterLaw_nonneg (q : ℕ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (x : Edge n × Bool) : 0 ≤ letterLaw q w x := by
  unfold letterLaw
  refine mul_nonneg (h0 _) ?_
  split_ifs
  · exact Coins.coefP_nonneg q
  · exact Coins.one_sub_coefP_nonneg q

theorem sum_letterLaw (q : ℕ) {w : Edge n → ℝ} (h1 : ∑ e, w e = 1) : ∑ x, letterLaw q w x = 1 := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ h1
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, letterLaw_true, letterLaw_false]
  ring

/-- The mean of `F` after one gate, edge by edge. -/
theorem sum_letterLaw_mul (q : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ x, letterLaw q w x * F (gateStep A x) =
      ∑ e, w e * (coefP q * F (Coins.step A e true) + (1 - coefP q) * F (Coins.step A e false)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, letterLaw_true, letterLaw_false]
  have ht : gateStep A (e, true) = Coins.step A e true := rfl
  have hf : gateStep A (e, false) = Coins.step A e false := rfl
  rw [ht, hf]
  ring

/-- One step of the annealed voter chain as a mean over the edge and the coin. -/
private theorem sum_step_eq_annVoter (q : ℕ) (w : Edge n → ℝ) (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ e, w e * (coefP q * F (Coins.step A e true) + (1 - coefP q) * F (Coins.step A e false)) =
      ∑ D, annVoter q w A D * F D := by
  rw [annVoter_apply_sum q w A F]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : IsConflict A e
  · simp only [h, ↓reduceIte, Coins.step_true h, Coins.step_false h]
  · simp only [h, ↓reduceIte, Coins.step_of_not_conflict h]
    ring

theorem wordEx_wordRun (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    wordEx (letterLaw q w) T (fun ω => F (wordRun gateStep A ω)) = ∑ D, (annVoter q w ^ T) A D * F D := by
  induction T generalizing A with
  | zero =>
    have hL : wordEx (letterLaw q w) 0 (fun ω => F (wordRun gateStep A ω)) = F A := by
      unfold wordEx wordW
      rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
      beta_reduce
      rw [wordRun_zero]
    have hR : ∑ D, (annVoter q w ^ 0) A D * F D = F A := by
      simp [Matrix.one_apply]
    rw [hL, hR]
  | succ T ih =>
    obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → ℝ, ∀ V, G V = ∑ D, (annVoter q w ^ T) V D * F D := ⟨_, fun _ => rfl⟩
    calc wordEx (letterLaw q w) (T + 1) (fun ω => F (wordRun gateStep A ω))
        = ∑ x, letterLaw q w x * wordEx (letterLaw q w) T
            (fun ω => F (wordRun gateStep A (Fin.cons x ω : Fin (T + 1) → Edge n × Bool))) := wordEx_succ _ _ _
      _ = ∑ x, letterLaw q w x * G (gateStep A x) := by
          refine sum_congr rfl fun x _ => ?_
          simp only [wordRun_cons]
          rw [ih (gateStep A x), hG]
      _ = ∑ e, w e * (coefP q * G (Coins.step A e true) + (1 - coefP q) * G (Coins.step A e false)) :=
          sum_letterLaw_mul q w A G
      _ = ∑ V, annVoter q w A V * G V := sum_step_eq_annVoter q w A G
      _ = ∑ D, (annVoter q w ^ (T + 1)) A D * F D := by
          rw [annVoter_pow_succ_apply_sum T A F]
          exact sum_congr rfl fun V _ => by rw [hG]

/-- A path that is absorbed at some time is absorbed at the end. -/
private theorem absorbed_wordRun {T : ℕ} (A : Finset (Fin n)) (ω : Fin T → Edge n × Bool) (t : ℕ)
    (h : Absorbed (path gateStep A ω t)) : Absorbed (wordRun gateStep A ω) := by
  induction T generalizing A t with
  | zero =>
    have h0 : path gateStep A ω t = A := by cases t <;> rfl
    rw [h0] at h
    rw [wordRun_zero]
    exact h
  | succ T ih =>
    rw [wordRun_succ]
    cases t with
    | zero =>
      rw [path_zero] at h
      have h1 : Absorbed (gateStep A (ω 0)) := Coins.absorbed_step h (ω 0).1 (ω 0).2
      refine ih (gateStep A (ω 0)) (Fin.tail ω) 0 ?_
      rw [path_zero]
      exact h1
    | succ t =>
      rw [path_succ] at h
      exact ih (gateStep A (ω 0)) (Fin.tail ω) t h

private theorem notAbs_le_one (D : Finset (Fin n)) : Coins.notAbs D ≤ 1 := by
  unfold Coins.notAbs
  split_ifs <;> norm_num

/-- The probability that the voter chain from `A` is not absorbed after `T` gates. -/
theorem notAbs_eq_wordProb (q : ℕ) (w : Edge n → ℝ) (T : ℕ) (A : Finset (Fin n)) :
    ∑ D, (annVoter q w ^ T) A D * Coins.notAbs D =
      wordProb (letterLaw q w) T {ω | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} := by
  refine (wordEx_wordRun q w T A Coins.notAbs).symm.trans ?_
  unfold wordProb
  refine congrArg (wordEx (letterLaw q w) T) (funext fun ω => ?_)
  by_cases h : Absorbed (wordRun gateStep A ω)
  · have h1 : Coins.notAbs (wordRun gateStep A ω) = 0 := by rw [Coins.notAbs, ite_eq_left h]
    have hmem : ω ∉ {ω : Fin T → Edge n × Bool | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} := by
      intro hω
      have h2 : ¬ Absorbed (path gateStep A ω T) := hω T le_rfl
      rw [path_last] at h2
      exact h2 h
    exact h1.trans (Set.indicator_of_notMem hmem (f := fun _ => (1 : ℝ))).symm
  · have h1 : Coins.notAbs (wordRun gateStep A ω) = 1 := by rw [Coins.notAbs, ite_eq_right h]
    have hmem : ω ∈ {ω : Fin T → Edge n × Bool | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} :=
      fun t _ ht => h (absorbed_wordRun A ω t ht)
    exact h1.trans (Set.indicator_of_mem hmem (fun _ => (1 : ℝ))).symm

/-- The probability that the voter chain is not absorbed does not increase with the number of gates. -/
theorem notAbs_antitone (q : ℕ) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (A : Finset (Fin n)) :
    Antitone fun T : ℕ => ∑ D, (annVoter q w ^ T) A D * Coins.notAbs D := by
  have hstep : ∀ V : Finset (Fin n), ∑ D, annVoter q w V D * Coins.notAbs D ≤ Coins.notAbs V := by
    intro V
    by_cases hV : Absorbed V
    · have h2 : ∑ D, annVoter q w V D * Coins.notAbs D = Coins.notAbs V := by
        simp_rw [annVoter_absorbed h1 hV]
        simp
      exact h2.le
    · have h2 : Coins.notAbs V = 1 := by rw [Coins.notAbs, ite_eq_right hV]
      calc ∑ D, annVoter q w V D * Coins.notAbs D ≤ ∑ D, annVoter q w V D :=
            sum_le_sum fun D _ => mul_le_of_le_one_right (annVoter_nonneg h0 V D) (notAbs_le_one D)
        _ = 1 := annVoter_row_sum h1 V
        _ = Coins.notAbs V := h2.symm
  have main : ∀ T : ℕ, ∑ D, (annVoter q w ^ (T + 1)) A D * Coins.notAbs D ≤
      ∑ D, (annVoter q w ^ T) A D * Coins.notAbs D := by
    intro T
    calc ∑ D, (annVoter q w ^ (T + 1)) A D * Coins.notAbs D
        = ∑ V, (annVoter q w ^ T) A V * ∑ D, annVoter q w V D * Coins.notAbs D := by
          simp_rw [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ V, (annVoter q w ^ T) A V * Coins.notAbs V :=
          sum_le_sum fun V _ => mul_le_mul_of_nonneg_left (hstep V) (annVoter_pow_nonneg h0 T A V)
  exact antitone_nat_of_succ_le main

end StrongDesign.SlowestGraph

end
