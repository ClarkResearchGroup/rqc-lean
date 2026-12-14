import RqcLean.Probability.IIDWord
import RqcLean.Probability.Bernoulli

/-!
# Tail bounds and drift arguments for i.i.d. words

Companion to `RqcLean/Probability/IIDWord.lean`: tail bounds for words `ω : Fin T → α` with i.i.d. letters of
law `π` (`π ≥ 0`, `∑ π = 1`), Hoeffding's bound on a product of finite spaces, and supermartingale arguments for
chains driven by a word.

* Markov and Chebyshev: `wordProb_ge_le` (`P(a ≤ F) ≤ E F / a`), `wordProb_abs_sub_ge_le`
  (`P(a ≤ |F − m|) ≤ E (F − m)² / a²`).
* Counting letters of a set `A`, `letterCount A ω = #{t | ω t ∈ A}`, with `a = ∑ x ∈ A, π x`:
  `wordEx_letterCount` (mean `a T`), `wordEx_exp_letterCount` (moment generating function
  `(1 − a + a eˢ)ᵀ`), and the multiplicative Chernoff bounds `wordProb_letterCount_le`
  (`P(count ≤ (1 − δ) a T) ≤ exp(−δ² a T / 2)`) and `wordProb_letterCount_ge`
  (`P((1 + δ) a T ≤ count) ≤ exp(−δ² a T / 3)`), for `δ ∈ [0, 1]`.
* Independent events on a product of finite spaces: `prod_hoeffding_lower`, the lower tail
  `exp(−2 δ² n)` for the number of coordinates `i` with `x i ∈ S i` when each event has weight at least `ρ`.
* Chains driven by a word: `wordRun step s ω` applies the letters of `ω` in order (`wordRun_zero`,
  `wordRun_cons`, `wordRun_succ`); `wordVisits step Bad s ω` says that the run from `s` is in `Bad` after some
  prefix of `ω` (lengths `0, …, T`; `wordVisits_iff`).
  * `wordEx_wordRun_drift`: `E f(run) ≤ rᵀ f(s₀) + c ∑_{i<T} rⁱ` under `E f(step s ·) ≤ r f(s) + c`.
  * `wordProb_wordVisits_le_leak`, `wordProb_wordVisits_le`: a nonnegative function that is `≥ 1` on `Bad`
    and grows by at most `c` per step outside `Bad` bounds the probability of visiting `Bad` by `f(s₀) + c T`
    (by `f(s₀)` when `c = 0`).
  * `wordProb_not_wordVisits_le`: a nonnegative `g` that drops by `1` per step in expectation outside
    `Target` gives `P(no visit to Target) ≤ g(s₀) / T`.
-/

open Finset
open Real (exp exp_add exp_pos exp_sum exp_le_exp exp_le_one_iff one_le_exp add_one_le_exp)

noncomputable section

namespace Rqc

/-! ## Elementary inequalities -/

/-- `e^{−δ} ≤ 1 − δ + δ²/2` for `δ ∈ [0, 1]`. -/
theorem exp_neg_le_quad {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  have hx : |(-δ)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := (abs_le.mp (Real.exp_bound hx (n := 4) (by norm_num))).2
  rw [abs_neg, abs_of_nonneg h0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [pow_nonneg h0 3, mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)]

/-- `eˣ ≤ 1 + x + 2x²/3` for `x ∈ [0, 1/2]`. -/
theorem exp_le_quad {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp x ≤ 1 + x + 2 * x ^ 2 / 3 := by
  have hx : |x| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have h := (abs_le.mp (Real.exp_bound hx (n := 3) (by norm_num))).2
  rw [abs_of_nonneg h0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [pow_nonneg h0 2, mul_nonneg (pow_nonneg h0 2) (sub_nonneg.2 h1)]

/-- `exp(s · #{k | p k}) = ∏ₖ (eˢ if p k else 1)`. -/
theorem exp_mul_card_filter {κ : Type*} [Fintype κ] (p : κ → Prop) [DecidablePred p] (s : ℝ) :
    exp (s * (#{k | p k} : ℕ)) = ∏ k, if p k then exp s else 1 := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, exp_sum]
  refine prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- A weight of total mass one integrated against a two-valued function. -/
theorem sum_mul_ite_mem {β : Type*} [Fintype β] [DecidableEq β] {w : β → ℝ} (hw : ∑ x, w x = 1)
    (A : Finset β) (u v : ℝ) :
    ∑ x, w x * (if x ∈ A then u else v) = v + (u - v) * ∑ x ∈ A, w x := by
  have h : ∀ x, w x * (if x ∈ A then u else v) = v * w x + (if x ∈ A then (u - v) * w x else 0) := by
    intro x
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, ← Finset.mul_sum, hw,
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  ring

variable {α : Type*} [Fintype α] {π : α → ℝ}

/-! ## Markov and Chebyshev -/

/-- Integrating `A x + K` against a weight of total mass one. -/
theorem sum_mul_add_const (hπ1 : ∑ x, π x = 1) (A : α → ℝ) (K : ℝ) :
    ∑ x, π x * (A x + K) = ∑ x, π x * A x + K := by
  rw [Finset.sum_congr rfl fun x _ => mul_add (π x) (A x) K, sum_add_distrib, ← sum_mul, hπ1, one_mul]

theorem wordProb_empty (π : α → ℝ) (T : ℕ) : wordProb π T ∅ = 0 := by
  simp [wordProb, wordEx]

/-- **Markov's inequality.** -/
theorem wordProb_ge_le (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} {F : (Fin T → α) → ℝ} (hF : ∀ ω, 0 ≤ F ω) {a : ℝ}
    (ha : 0 < a) : wordProb π T {ω | a ≤ F ω} ≤ wordEx π T F / a := by
  unfold wordProb
  rw [div_eq_inv_mul, ← wordEx_const_mul]
  refine wordEx_mono hπ0 fun ω => ?_
  by_cases h : a ≤ F ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | a ≤ F ω} from h)]
    calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
      _ ≤ a⁻¹ * F ω := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | a ≤ F ω} from h)]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hF ω)

/-- **Chebyshev's inequality** (second moment about any centre `m`; `m = wordEx π T F` gives the variance
form). -/
theorem wordProb_abs_sub_ge_le (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ} (F : (Fin T → α) → ℝ) (m : ℝ) {a : ℝ}
    (ha : 0 < a) :
    wordProb π T {ω | a ≤ |F ω - m|} ≤ wordEx π T (fun ω => (F ω - m) ^ 2) / a ^ 2 := by
  have hset : {ω | a ≤ |F ω - m|} = {ω | a ^ 2 ≤ (F ω - m) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (F ω - m)]
    exact (pow_le_pow_iff_left₀ ha.le (abs_nonneg _) two_ne_zero).symm
  rw [hset]
  exact wordProb_ge_le hπ0 (fun ω => sq_nonneg _) (by positivity)

/-! ## Counting letters -/

section Count

variable [DecidableEq α]

/-- The number of letters of `ω` in `A`. -/
def letterCount (A : Finset α) {T : ℕ} (ω : Fin T → α) : ℕ := #{t | ω t ∈ A}

omit [Fintype α] in
theorem letterCount_eq_sum (A : Finset α) {T : ℕ} (ω : Fin T → α) :
    (letterCount A ω : ℝ) = ∑ t, if ω t ∈ A then (1 : ℝ) else 0 := by
  rw [letterCount, Finset.card_filter, Nat.cast_sum]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

omit [Fintype α] in
theorem letterCount_cons (A : Finset α) {T : ℕ} (x : α) (ω : Fin T → α) :
    (letterCount A (Fin.cons x ω : Fin (T + 1) → α) : ℝ) = (if x ∈ A then 1 else 0) + letterCount A ω := by
  rw [letterCount_eq_sum, letterCount_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The mean number of letters in `A` is `a T`. -/
theorem wordEx_letterCount (hπ1 : ∑ x, π x = 1) (A : Finset α) (T : ℕ) :
    wordEx π T (fun ω => (letterCount A ω : ℝ)) = (∑ x ∈ A, π x) * T := by
  induction T with
  | zero =>
    have h : ∀ ω : Fin 0 → α, (letterCount A ω : ℝ) = 0 := fun ω => by simp [letterCount_eq_sum]
    simp only [h, wordEx_const hπ1]
    simp
  | succ T ih =>
    rw [wordEx_succ]
    have h : ∀ x, π x * wordEx π T (fun ω => (letterCount A (Fin.cons x ω : Fin (T + 1) → α) : ℝ)) =
        π x * (if x ∈ A then 1 else 0) + π x * ((∑ x ∈ A, π x) * T) := by
      intro x
      simp only [letterCount_cons]
      rw [wordEx_add, wordEx_const hπ1, ih, mul_add]
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1,
      sum_mul_ite_mem hπ1]
    push_cast
    ring

omit [Fintype α] in
theorem exp_mul_letterCount (A : Finset α) {T : ℕ} (ω : Fin T → α) (s : ℝ) :
    exp (s * letterCount A ω) = ∏ t, if ω t ∈ A then exp s else 1 :=
  exp_mul_card_filter (fun t => ω t ∈ A) s

/-- **Moment generating function** of the number of letters in `A`. -/
theorem wordEx_exp_letterCount (hπ1 : ∑ x, π x = 1) (A : Finset α) (T : ℕ) (s : ℝ) :
    wordEx π T (fun ω => exp (s * letterCount A ω)) =
      (1 - ∑ x ∈ A, π x + (∑ x ∈ A, π x) * exp s) ^ T := by
  simp_rw [exp_mul_letterCount]
  rw [wordEx_prod π T (fun _ x => if x ∈ A then exp s else 1), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sum_mul_ite_mem hπ1]
  congr 1
  ring

omit [DecidableEq α] in
theorem sum_mem_le_one (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A : Finset α) : ∑ x ∈ A, π x ≤ 1 :=
  hπ1 ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ => hπ0 x

/-- **Chernoff lower tail.** For `δ ∈ [0, 1]`, `P(count ≤ (1 − δ) a T) ≤ exp(−δ² a T / 2)`. -/
theorem wordProb_letterCount_le (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A : Finset α) (T : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    wordProb π T {ω | (letterCount A ω : ℝ) ≤ (1 - δ) * (∑ x ∈ A, π x) * T} ≤
      exp (-(δ ^ 2 * (∑ x ∈ A, π x) * T / 2)) := by
  have ha1 := sum_mem_le_one hπ0 hπ1 A
  set a := ∑ x ∈ A, π x with ha
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hπ0 x
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hpt : ∀ ω : Fin T → α, {ω | (letterCount A ω : ℝ) ≤ (1 - δ) * a * T}.indicator (fun _ => (1 : ℝ)) ω ≤
      exp (δ * ((1 - δ) * a * T)) * exp (-δ * letterCount A ω) := by
    intro ω
    rw [← exp_add]
    by_cases h : (letterCount A ω : ℝ) ≤ (1 - δ) * a * T
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (letterCount A ω : ℝ) ≤ (1 - δ) * a * T} from h)]
      exact one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h hδ0])
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (letterCount A ω : ℝ) ≤ (1 - δ) * a * T} from h)]
      exact (exp_pos _).le
  have hbase : 0 ≤ 1 - a + a * exp (-δ) := by
    have := exp_pos (-δ)
    nlinarith
  have hstep : 1 - a + a * exp (-δ) ≤ exp (a * (exp (-δ) - 1)) := by
    have := add_one_le_exp (a * (exp (-δ) - 1))
    linarith
  have key := exp_neg_le_quad hδ0 hδ1
  have hk : a * T * (exp (-δ) - (1 - δ + δ ^ 2 / 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 hT0) (sub_nonpos.2 key)
  calc wordProb π T {ω | (letterCount A ω : ℝ) ≤ (1 - δ) * a * T}
      ≤ wordEx π T (fun ω => exp (δ * ((1 - δ) * a * T)) * exp (-δ * letterCount A ω)) :=
        wordEx_mono hπ0 hpt
    _ = exp (δ * ((1 - δ) * a * T)) * (1 - a + a * exp (-δ)) ^ T := by
        rw [wordEx_const_mul, wordEx_exp_letterCount hπ1]
    _ ≤ exp (δ * ((1 - δ) * a * T)) * exp (a * (exp (-δ) - 1)) ^ T :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hstep T) (exp_pos _).le
    _ = exp (δ * ((1 - δ) * a * T) + T * (a * (exp (-δ) - 1))) := by
        rw [← Real.exp_nat_mul, ← exp_add]
    _ ≤ exp (-(δ ^ 2 * a * T / 2)) := by
        rw [exp_le_exp]
        nlinarith [hk]

/-- **Chernoff upper tail.** For `δ ∈ [0, 1]`, `P((1 + δ) a T ≤ count) ≤ exp(−δ² a T / 3)`. -/
theorem wordProb_letterCount_ge (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (A : Finset α) (T : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    wordProb π T {ω | (1 + δ) * (∑ x ∈ A, π x) * T ≤ (letterCount A ω : ℝ)} ≤
      exp (-(δ ^ 2 * (∑ x ∈ A, π x) * T / 3)) := by
  have ha1 := sum_mem_le_one hπ0 hπ1 A
  set a := ∑ x ∈ A, π x with ha
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hπ0 x
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set l := δ / 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have hpt : ∀ ω : Fin T → α, {ω | (1 + δ) * a * T ≤ (letterCount A ω : ℝ)}.indicator (fun _ => (1 : ℝ)) ω ≤
      exp (-(l * ((1 + δ) * a * T))) * exp (l * letterCount A ω) := by
    intro ω
    rw [← exp_add]
    by_cases h : (1 + δ) * a * T ≤ (letterCount A ω : ℝ)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (1 + δ) * a * T ≤ (letterCount A ω : ℝ)} from h)]
      exact one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h hl0])
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (1 + δ) * a * T ≤ (letterCount A ω : ℝ)} from h)]
      exact (exp_pos _).le
  have hbase : 0 ≤ 1 - a + a * exp l := by
    have := exp_pos l
    nlinarith
  have hstep : 1 - a + a * exp l ≤ exp (a * (exp l - 1)) := by
    have := add_one_le_exp (a * (exp l - 1))
    linarith
  have key := exp_le_quad hl0 (by rw [hl]; linarith)
  have hk : a * T * (exp l - (1 + l + 2 * l ^ 2 / 3)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 hT0) (sub_nonpos.2 key)
  calc wordProb π T {ω | (1 + δ) * a * T ≤ (letterCount A ω : ℝ)}
      ≤ wordEx π T (fun ω => exp (-(l * ((1 + δ) * a * T))) * exp (l * letterCount A ω)) :=
        wordEx_mono hπ0 hpt
    _ = exp (-(l * ((1 + δ) * a * T))) * (1 - a + a * exp l) ^ T := by
        rw [wordEx_const_mul, wordEx_exp_letterCount hπ1]
    _ ≤ exp (-(l * ((1 + δ) * a * T))) * exp (a * (exp l - 1)) ^ T :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hstep T) (exp_pos _).le
    _ = exp (-(l * ((1 + δ) * a * T)) + T * (a * (exp l - 1))) := by
        rw [← Real.exp_nat_mul, ← exp_add]
    _ ≤ exp (-(δ ^ 2 * a * T / 3)) := by
        rw [exp_le_exp, hl]
        rw [hl] at hk
        nlinarith [hk]

end Count

/-! ## Independent events on a product of finite spaces -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

/-- **Hoeffding lower tail on a product space.** Each coordinate `x i` is drawn from the weight `μ i`, and the
event `x i ∈ S i` has weight at least `ρ ∈ [0, 1]`. The product weight of the configurations in which at most
`(ρ − δ) n` of the `n` events occur is at most `exp(−2 δ² n)`. -/
theorem prod_hoeffding_lower (μ : ∀ i, Ω i → ℝ) (hμ0 : ∀ i x, 0 ≤ μ i x) (hμ1 : ∀ i, ∑ x, μ i x = 1)
    (S : ∀ i, Finset (Ω i)) {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ i, ρ ≤ ∑ x ∈ S i, μ i x)
    (hδ : 0 ≤ δ) :
    ∑ x : (∀ i, Ω i), (∏ i, μ i (x i)) *
        (if (#{i | x i ∈ S i} : ℝ) ≤ (ρ - δ) * Fintype.card ι then 1 else 0) ≤
      exp (-(2 * δ ^ 2 * Fintype.card ι)) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  set t : ℝ := 4 * δ with ht
  have ht0 : 0 ≤ t := by positivity
  have hpt : ∀ x : (∀ i, Ω i),
      (if (#{i | x i ∈ S i} : ℝ) ≤ (ρ - δ) * n then (1 : ℝ) else 0) ≤
        exp (t * ((ρ - δ) * n)) * ∏ i, (if x i ∈ S i then exp (-t) else 1) := by
    intro x
    rw [← exp_mul_card_filter (fun i => x i ∈ S i) (-t), ← exp_add]
    split_ifs with h
    · exact one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h ht0])
    · exact (exp_pos _).le
  have hp1 : ∀ i, ∑ y ∈ S i, μ i y ≤ 1 := fun i =>
    hμ1 i ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hμ0 i y
  have hfac : ∀ i ∈ (univ : Finset ι), 0 ≤ ∑ y, μ i y * (if y ∈ S i then exp (-t) else 1) := fun i _ =>
    sum_nonneg fun y _ => mul_nonneg (hμ0 i y) (by split_ifs <;> positivity)
  have hfac' : ∀ i ∈ (univ : Finset ι),
      ∑ y, μ i y * (if y ∈ S i then exp (-t) else 1) ≤ exp (-t * ρ + (-t) ^ 2 / 8) := by
    intro i _
    rw [sum_mul_ite_mem (hμ1 i)]
    have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have := hρ i
    calc 1 + (exp (-t) - 1) * ∑ x ∈ S i, μ i x ≤ 1 + (exp (-t) - 1) * ρ := by nlinarith
      _ = 1 - ρ + ρ * exp (-t) := by ring
      _ ≤ _ := bernoulli_mgf_le hρ0 hρ1 (-t)
  calc ∑ x : (∀ i, Ω i), (∏ i, μ i (x i)) *
        (if (#{i | x i ∈ S i} : ℝ) ≤ (ρ - δ) * n then 1 else 0)
      ≤ ∑ x : (∀ i, Ω i), (∏ i, μ i (x i)) *
          (exp (t * ((ρ - δ) * n)) * ∏ i, (if x i ∈ S i then exp (-t) else 1)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (prod_nonneg fun i _ => hμ0 i (x i))
    _ = exp (t * ((ρ - δ) * n)) * ∏ i, ∑ y, μ i y * (if y ∈ S i then exp (-t) else 1) := by
        rw [Fintype.prod_sum (fun i y => μ i y * (if y ∈ S i then exp (-t) else 1)), Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ ≤ exp (t * ((ρ - δ) * n)) * ∏ _i : ι, exp (-t * ρ + (-t) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ hfac hfac') (exp_pos _).le
    _ = exp (-(2 * δ ^ 2 * n)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← exp_add, ht]
        congr 1
        ring

end Product

/-! ## Chains driven by a word -/

section Chain

variable {S : Type*} (step : S → α → S)

/-- The state reached from `s` by applying the letters of `ω` in order. -/
def wordRun : {T : ℕ} → S → (Fin T → α) → S
  | 0, s, _ => s
  | _ + 1, s, ω => wordRun (step s (ω 0)) (Fin.tail ω)

/-- The run from `s` is in `Bad` after some prefix of `ω` (of length `0, …, T`, see `wordVisits_iff`). -/
def wordVisits (Bad : Set S) : {T : ℕ} → S → (Fin T → α) → Prop
  | 0, s, _ => s ∈ Bad
  | _ + 1, s, ω => s ∈ Bad ∨ wordVisits Bad (step s (ω 0)) (Fin.tail ω)

omit [Fintype α] in
theorem wordRun_zero (s : S) (ω : Fin 0 → α) : wordRun step s ω = s := rfl

omit [Fintype α] in
theorem wordRun_succ {T : ℕ} (s : S) (ω : Fin (T + 1) → α) :
    wordRun step s ω = wordRun step (step s (ω 0)) (Fin.tail ω) := rfl

omit [Fintype α] in
theorem wordRun_cons {T : ℕ} (s : S) (x : α) (ω : Fin T → α) :
    wordRun step s (Fin.cons x ω : Fin (T + 1) → α) = wordRun step (step s x) ω := by
  rw [wordRun_succ, Fin.cons_zero, Fin.tail_cons]

omit [Fintype α] in
theorem wordVisits_zero (Bad : Set S) (s : S) (ω : Fin 0 → α) : wordVisits step Bad s ω ↔ s ∈ Bad :=
  Iff.rfl

omit [Fintype α] in
theorem wordVisits_succ (Bad : Set S) {T : ℕ} (s : S) (ω : Fin (T + 1) → α) :
    wordVisits step Bad s ω ↔ s ∈ Bad ∨ wordVisits step Bad (step s (ω 0)) (Fin.tail ω) := Iff.rfl

omit [Fintype α] in
theorem wordVisits_cons (Bad : Set S) {T : ℕ} (s : S) (x : α) (ω : Fin T → α) :
    wordVisits step Bad s (Fin.cons x ω : Fin (T + 1) → α) ↔ s ∈ Bad ∨ wordVisits step Bad (step s x) ω := by
  rw [wordVisits_succ, Fin.cons_zero, Fin.tail_cons]

omit [Fintype α] in
theorem prefix_succ_eq_cons {T k : ℕ} (ω : Fin (T + 1) → α) (hk : k ≤ T) (hk' : k + 1 ≤ T + 1) :
    (fun i : Fin (k + 1) => ω (Fin.castLE hk' i)) =
      Fin.cons (ω 0) (fun i : Fin k => Fin.tail ω (Fin.castLE hk i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact congrArg ω (Fin.ext (by simp))
  · simp only [Fin.cons_succ, Fin.tail]
    exact congrArg ω (Fin.ext (by simp))

omit [Fintype α] in
/-- `wordVisits` through prefixes: some prefix of `ω`, of length `k ≤ T`, leads from `s` into `Bad`. -/
theorem wordVisits_iff (Bad : Set S) {T : ℕ} (s : S) (ω : Fin T → α) :
    wordVisits step Bad s ω ↔
      ∃ (k : ℕ) (hk : k ≤ T), wordRun step s (fun i : Fin k => ω (Fin.castLE hk i)) ∈ Bad := by
  induction T generalizing s with
  | zero =>
    constructor
    · intro h
      exact ⟨0, le_rfl, h⟩
    · rintro ⟨k, hk, h⟩
      obtain rfl : k = 0 := by omega
      exact h
  | succ T ih =>
    rw [wordVisits_succ, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · refine ⟨k + 1, by omega, ?_⟩
        rw [prefix_succ_eq_cons ω hk, wordRun_cons]
        exact h
    · rintro ⟨k, hk, h⟩
      cases k with
      | zero => exact Or.inl h
      | succ k =>
        refine Or.inr ⟨k, by omega, ?_⟩
        rw [prefix_succ_eq_cons ω (by omega), wordRun_cons] at h
        exact h

/-- Conditioning a probability on the first letter. -/
theorem wordProb_succ (π : α → ℝ) (T : ℕ) (A : Set (Fin (T + 1) → α)) :
    wordProb π (T + 1) A = ∑ x, π x * wordProb π T {ω | (Fin.cons x ω : Fin (T + 1) → α) ∈ A} := by
  unfold wordProb
  rw [wordEx_succ]
  rfl

/-- **Drift.** If `E f(step s ·) ≤ r f(s) + c` for every state, then
`E f(wordRun s₀ ω) ≤ rᵀ f(s₀) + c ∑_{i<T} rⁱ`. -/
theorem wordEx_wordRun_drift (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (f : S → ℝ) {r c : ℝ}
    (hr : 0 ≤ r) (hf : ∀ s, ∑ x, π x * f (step s x) ≤ r * f s + c) (T : ℕ) (s₀ : S) :
    wordEx π T (fun ω => f (wordRun step s₀ ω)) ≤ r ^ T * f s₀ + c * ∑ i ∈ range T, r ^ i := by
  induction T generalizing s₀ with
  | zero =>
    simp only [wordRun_zero, wordEx_const hπ1]
    simp
  | succ T ih =>
    rw [wordEx_succ]
    simp only [wordRun_cons]
    set K := c * ∑ i ∈ range T, r ^ i
    have hA : ∑ x, π x * (r ^ T * f (step s₀ x)) = r ^ T * ∑ x, π x * f (step s₀ x) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    calc ∑ x, π x * wordEx π T (fun ω => f (wordRun step (step s₀ x) ω))
        ≤ ∑ x, π x * (r ^ T * f (step s₀ x) + K) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (hπ0 x)
      _ = r ^ T * ∑ x, π x * f (step s₀ x) + K := by
          rw [sum_mul_add_const hπ1 (fun x => r ^ T * f (step s₀ x)) K, hA]
      _ ≤ r ^ T * (r * f s₀ + c) + K :=
          add_le_add (mul_le_mul_of_nonneg_left (hf s₀) (pow_nonneg hr T)) le_rfl
      _ = r ^ (T + 1) * f s₀ + c * ∑ i ∈ range (T + 1), r ^ i := by
          rw [sum_range_succ]
          ring

/-- **Visiting a set, with an additive leak.** Let `f ≥ 0`, `f ≥ 1` on `Bad`, and `E f(step s ·) ≤ f(s) + c`
for `s ∉ Bad`. The probability that the run visits `Bad` within `T` steps is at most `f(s₀) + c T`. -/
theorem wordProb_wordVisits_le_leak (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (Bad : Set S) (f : S → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf0 : ∀ s, 0 ≤ f s) (hfB : ∀ s ∈ Bad, 1 ≤ f s)
    (hf : ∀ s ∉ Bad, ∑ x, π x * f (step s x) ≤ f s + c) (T : ℕ) (s₀ : S) :
    wordProb π T {ω | wordVisits step Bad s₀ ω} ≤ f s₀ + c * T := by
  have hcT : ∀ T : ℕ, 0 ≤ c * T := fun T => mul_nonneg hc (Nat.cast_nonneg T)
  by_cases h : s₀ ∈ Bad
  · calc _ ≤ 1 := wordProb_le_one hπ0 hπ1 _
      _ ≤ f s₀ := hfB s₀ h
      _ ≤ f s₀ + c * T := le_add_of_nonneg_right (hcT T)
  induction T generalizing s₀ with
  | zero =>
    have he : {ω : Fin 0 → α | wordVisits step Bad s₀ ω} = ∅ := by
      ext ω
      simp only [wordVisits_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact h
    rw [he, wordProb_empty]
    exact add_nonneg (hf0 s₀) (hcT 0)
  | succ T ih =>
    rw [wordProb_succ]
    have hset : ∀ x, {ω : Fin T → α | (Fin.cons x ω : Fin (T + 1) → α) ∈ {ω | wordVisits step Bad s₀ ω}} =
        {ω | wordVisits step Bad (step s₀ x) ω} := by
      intro x
      ext ω
      simp only [Set.mem_ofPred_eq, wordVisits_cons, h, false_or]
    simp_rw [hset]
    have hih : ∀ x, wordProb π T {ω | wordVisits step Bad (step s₀ x) ω} ≤ f (step s₀ x) + c * T := by
      intro x
      by_cases hx : step s₀ x ∈ Bad
      · calc _ ≤ 1 := wordProb_le_one hπ0 hπ1 _
          _ ≤ f (step s₀ x) := hfB _ hx
          _ ≤ f (step s₀ x) + c * T := le_add_of_nonneg_right (hcT T)
      · exact ih _ hx
    calc ∑ x, π x * wordProb π T {ω | wordVisits step Bad (step s₀ x) ω}
        ≤ ∑ x, π x * (f (step s₀ x) + c * T) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hih x) (hπ0 x)
      _ = ∑ x, π x * f (step s₀ x) + c * T := by
          rw [sum_mul_add_const hπ1 (fun x => f (step s₀ x)) (c * T)]
      _ ≤ f s₀ + c * (T + 1 : ℕ) := by
          have := hf s₀ h
          push_cast
          linarith

/-- **Visiting a set, superharmonic bound.** Let `f ≥ 0`, `f ≥ 1` on `Bad`, and `E f(step s ·) ≤ f(s)` for
`s ∉ Bad`. The probability that the run visits `Bad` within `T` steps is at most `f(s₀)`. -/
theorem wordProb_wordVisits_le (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (Bad : Set S) (f : S → ℝ)
    (hf0 : ∀ s, 0 ≤ f s) (hfB : ∀ s ∈ Bad, 1 ≤ f s)
    (hf : ∀ s ∉ Bad, ∑ x, π x * f (step s x) ≤ f s) (T : ℕ) (s₀ : S) :
    wordProb π T {ω | wordVisits step Bad s₀ ω} ≤ f s₀ := by
  have h := wordProb_wordVisits_le_leak step hπ0 hπ1 Bad f le_rfl hf0 hfB
    (fun s hs => by rw [add_zero]; exact hf s hs) T s₀
  rwa [zero_mul, add_zero] at h

/-- `T · P(no visit to Target within T steps) ≤ g(s₀)` when `g ≥ 0` drops by `1` per step in expectation
outside `Target`. -/
theorem mul_wordProb_not_wordVisits_le (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (Target : Set S)
    (g : S → ℝ) (hg0 : ∀ s, 0 ≤ g s) (hg : ∀ s ∉ Target, ∑ x, π x * g (step s x) ≤ g s - 1) (T : ℕ)
    (s₀ : S) : (T : ℝ) * wordProb π T {ω | ¬ wordVisits step Target s₀ ω} ≤ g s₀ := by
  induction T generalizing s₀ with
  | zero => simpa using hg0 s₀
  | succ T ih =>
    by_cases h : s₀ ∈ Target
    · have he : {ω : Fin (T + 1) → α | ¬ wordVisits step Target s₀ ω} = ∅ := by
        ext ω
        simp only [wordVisits_succ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Or.inl h
      rw [he, wordProb_empty, mul_zero]
      exact hg0 s₀
    · rw [wordProb_succ]
      have hset : ∀ x, {ω : Fin T → α |
          (Fin.cons x ω : Fin (T + 1) → α) ∈ {ω | ¬ wordVisits step Target s₀ ω}} =
          {ω | ¬ wordVisits step Target (step s₀ x) ω} := by
        intro x
        ext ω
        simp only [Set.mem_ofPred_eq, wordVisits_cons, h, false_or]
      simp_rw [hset]
      set P : α → ℝ := fun x => wordProb π T {ω | ¬ wordVisits step Target (step s₀ x) ω} with hP
      have hsum1 : ∑ x, π x * P x ≤ 1 := by
        calc ∑ x, π x * P x ≤ ∑ x, π x * 1 :=
              sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (wordProb_le_one hπ0 hπ1 _) (hπ0 x)
          _ = 1 := by simp [hπ1]
      have hsumT : (T : ℝ) * ∑ x, π x * P x ≤ g s₀ - 1 := by
        rw [mul_sum]
        calc ∑ x, (T : ℝ) * (π x * P x) = ∑ x, π x * ((T : ℝ) * P x) :=
              sum_congr rfl fun x _ => by ring
          _ ≤ ∑ x, π x * g (step s₀ x) :=
              sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _) (hπ0 x)
          _ ≤ g s₀ - 1 := hg s₀ h
      have he : ((T + 1 : ℕ) : ℝ) * ∑ x, π x * P x = (T : ℝ) * ∑ x, π x * P x + ∑ x, π x * P x := by
        push_cast
        ring
      rw [he]
      linarith

/-- **Hitting time.** If `g ≥ 0` drops by `1` per step in expectation outside `Target`, the probability that
no prefix of length `≤ T` leads into `Target` is at most `g(s₀) / T`. -/
theorem wordProb_not_wordVisits_le (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (Target : Set S)
    (g : S → ℝ) (hg0 : ∀ s, 0 ≤ g s) (hg : ∀ s ∉ Target, ∑ x, π x * g (step s x) ≤ g s - 1) {T : ℕ}
    (hT : 0 < T) (s₀ : S) : wordProb π T {ω | ¬ wordVisits step Target s₀ ω} ≤ g s₀ / T := by
  rw [le_div_iff₀ (by exact_mod_cast hT), mul_comm]
  exact mul_wordProb_not_wordVisits_le step hπ0 hπ1 Target g hg0 hg T s₀

end Chain

end Rqc
