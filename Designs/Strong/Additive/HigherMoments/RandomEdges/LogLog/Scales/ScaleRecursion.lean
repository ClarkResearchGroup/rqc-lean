import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The recursion over the scales, for real sequences

No graph and no quantum object occurs here. The scales are `l = 0, …, J`; the coarsest one is `0`. The potential of
scale `l` decreases at a rate of order `2^l / e`.

## Main results

* `rec_decay`: a contraction with a constant error, iterated.
* `scales_induction`: the potential of scale `0` at the final time is at most `v`, if each scale runs long enough.
* `sum_scales_le`: the sum of the logarithmic costs over all scales is `O(X (1 + log (1 + ell)))`. A bound `X` on the
  cost of each single scale would give a factor `J`; the sum over the late scales telescopes.
* `sum_durations_le`: the total time of all scales.
* `phi_zero_le`: the error `n² (b₁/β)^K` at scale `0` is small when `K` is of order `1 + log n + log (1/v)`.
* `exists_Lc`, `exp_duration_le`: the choice of the durations.
-/


namespace StrongKDesign.ScaleChain

open Finset

/-- `W (t+1) ≤ (1−a) W t + a B` for `s` steps. -/
theorem rec_decay {W : ℕ → ℝ} {a B M : ℝ} (ha1 : a ≤ 1) (hB : 0 ≤ B) (hM : 0 ≤ M) {t₀ : ℕ} (s : ℕ)
    (h : ∀ i < s, W (t₀ + i + 1) ≤ (1 - a) * W (t₀ + i) + a * B) (h0 : W t₀ ≤ M) :
    W (t₀ + s) ≤ B + Real.exp (-(a * s)) * M := by
  have h1 : ∀ i ≤ s, W (t₀ + i) ≤ B + (1 - a) ^ i * M := by
    intro i
    induction i with
    | zero => intro _; simpa using h0.trans (by linarith)
    | succ i ih =>
      intro hi
      have a1 := h i (by omega)
      have a2 := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.2 ha1)
      rw [← add_assoc, pow_succ]
      linarith
  refine (h1 s le_rfl).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hM))
  calc (1 - a) ^ s ≤ Real.exp (-a) ^ s := pow_le_pow_left₀ (sub_nonneg.2 ha1) (Real.one_sub_le_exp_neg a) s
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The induction over the scales `l = J, …, 0`, for real sequences. `W l t` is the potential of scale `l` at time
`t` when the total time `N` is fixed in advance. Scale `l` runs for `s l` steps, decreases by the factor `1 - a l`
per step up to an error `C₆ r l` (`hstep`), and a passage to the next scale costs `C₅ r (l + 1)` (`hchange`). -/
theorem scales_induction {J TB N : ℕ} (hJ : 1 ≤ J) {W : ℕ → ℕ → ℝ} {a r : ℕ → ℝ} {s : ℕ → ℕ}
    {C₆ C₅ B₀ M v : ℝ} (hC₆ : 0 ≤ C₆) (hC₅ : 0 ≤ C₅) (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (hr : ∀ l, 0 ≤ r l)
    (ha : ∀ l ≤ J, a l ≤ 1)
    (hstep : ∀ l, 1 ≤ l → l ≤ J → ∀ t, TB ≤ t → t < N → W l (t + 1) ≤ (1 - a l) * W l t + a l * (C₆ * r l))
    (hstep0 : ∀ t, TB ≤ t → t < N → W 0 (t + 1) ≤ (1 - a 0) * W 0 t + a 0 * B₀)
    (hchange : ∀ l < J, ∀ t, TB ≤ t → t ≤ N → W l t ≤ W (l + 1) t + C₅ * r (l + 1))
    (hcrude : ∀ t, TB ≤ t → t ≤ N → W J t ≤ M)
    (hsJ : Real.exp (-(a J * s J)) * M ≤ C₆ * r J)
    (hs : ∀ l, 1 ≤ l → l < J → Real.exp (-(a l * s l)) * ((2 * C₆ + C₅) * r (l + 1)) ≤ C₆ * r l)
    (hs0 : Real.exp (-(a 0 * s 0)) * ((2 * C₆ + C₅) * r 1) ≤ v / 2) (hB₀v : B₀ ≤ v / 2)
    (hN : TB + ∑ l ∈ range (J + 1), s l ≤ N) : W 0 N ≤ v := by
  set T : ℕ → ℕ := fun l => TB + ∑ i ∈ Ico l (J + 1), s i with hT
  have hTB : ∀ l, TB ≤ T l := fun l => Nat.le_add_right _ _
  have hTs : ∀ l ≤ J, T l = T (l + 1) + s l := by
    intro l hl
    simp only [hT]
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    ring
  have key : ∀ i < J, ∀ t, T (J - i) ≤ t → t ≤ N → W (J - i) t ≤ 2 * C₆ * r (J - i) := by
    intro i
    induction i with
    | zero =>
      intro _ t ht htN
      rw [Nat.sub_zero] at ht ⊢
      have h1 := hTs J le_rfl
      have h2 := hTB (J + 1)
      obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + s J := ⟨t - s J, by omega⟩
      have h := rec_decay (W := W J) (ha J le_rfl) (mul_nonneg hC₆ (hr J)) hM (t₀ := t₀) (s J)
        (fun i hi => hstep J hJ le_rfl _ (by omega) (by omega)) (hcrude t₀ (by omega) (by omega))
      linarith
    | succ i ih =>
      intro hi t ht htN
      obtain ⟨l, hl⟩ : ∃ l, l = J - (i + 1) := ⟨_, rfl⟩
      have hl1 : J - i = l + 1 := by omega
      rw [hl1] at ih
      rw [← hl] at ht ⊢
      have h1 := hTs l (by omega)
      have h2 := hTB (l + 1)
      obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + s l := ⟨t - s l, by omega⟩
      have h3 := hchange l (by omega) t₀ (by omega) (by omega)
      have h4 := ih (by omega) t₀ (by omega) (by omega)
      have h := rec_decay (W := W l) (M := (2 * C₆ + C₅) * r (l + 1)) (ha l (by omega))
        (mul_nonneg hC₆ (hr l)) (mul_nonneg (by positivity) (hr _)) (t₀ := t₀) (s l)
        (fun i hi => hstep l (by omega) (by omega) _ (by omega) (by omega)) (by linarith)
      have h5 := hs l (by omega) (by omega)
      linarith
  have h1 : T 0 = T 1 + s 0 := hTs 0 (Nat.zero_le _)
  have h2 := hTB 1
  have hT0 : T 0 ≤ N := by simp only [hT]; rwa [← range_eq_Ico]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, N = t₀ + s 0 := ⟨N - s 0, by omega⟩
  have h3 := hchange 0 (by omega) t₀ (by omega) (by omega)
  have h4 := key (J - 1) (by omega) t₀ (by rw [Nat.sub_sub_self hJ]; omega) (by omega)
  rw [Nat.sub_sub_self hJ] at h4
  have h := rec_decay (W := W 0) (M := (2 * C₆ + C₅) * r 1) (ha 0 (Nat.zero_le _)) hB₀
    (mul_nonneg (by positivity) (hr 1)) (t₀ := t₀) (s 0)
    (fun i hi => hstep0 _ (by omega) (by omega)) (by linarith)
  rw [ht₀]
  linarith

/-- `1/2 < log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

/-- **The sum over the scales has only a double logarithm.** `ρ l` stands for the logarithm of the number of classes
at scale `l`, and `ell` bounds it. If `(e / 2^l) ρ l ≤ X` at every scale, then the sum of `(e / 2^l) (ρ (l+1) - ρ l)`
is at most `4 X (1 + log (1 + ell)) + e`, without a factor `J`. -/
theorem sum_scales_le {J : ℕ} {ρ : ℕ → ℝ} {e X ell : ℝ} (he : 0 ≤ e) (hX0 : 0 ≤ X) (hell : 0 ≤ ell)
    (hρ0 : ∀ l, 0 ≤ ρ l) (hρ : ∀ l, ρ l ≤ ρ (l + 1)) (hρJ : ρ J ≤ ell)
    (hX : ∀ l < J, e / 2 ^ (l + 1) * ρ (l + 1) ≤ X) :
    ∑ l ∈ range J, e / 2 ^ l * (ρ (l + 1) - ρ l) ≤ 4 * X * (1 + Real.log (1 + ell)) + e := by
  set l₀ := ⌈Real.log (1 + ell) / Real.log 2⌉₊ with hl₀
  have hL0 : 0 ≤ Real.log (1 + ell) := Real.log_nonneg (by linarith)
  have hlog := half_lt_log_two
  have hl₀' : (l₀ : ℝ) ≤ 2 * (1 + Real.log (1 + ell)) := by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hL0 (by linarith : 0 ≤ Real.log 2))).le
    have h2 : Real.log (1 + ell) / Real.log 2 ≤ 2 * Real.log (1 + ell) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hL0, hlog]
    linarith
  have hterm : ∀ l ∈ range J, e / 2 ^ l * (ρ (l + 1) - ρ l) ≤
      (if l < l₀ then 2 * X else 0) + e / (1 + ell) * (ρ (l + 1) - ρ l) := by
    intro l hl
    have hd0 : 0 ≤ ρ (l + 1) - ρ l := sub_nonneg.2 (hρ l)
    have h2l : (0 : ℝ) < 2 ^ l := by positivity
    split_ifs with h
    · have h1 := hX l (mem_range.1 hl)
      have h2 : e / 2 ^ l * (ρ (l + 1) - ρ l) ≤ e / 2 ^ l * ρ (l + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hρ0 l]) (by positivity)
      have h3 : e / 2 ^ l * ρ (l + 1) = 2 * (e / 2 ^ (l + 1) * ρ (l + 1)) := by rw [pow_succ]; field_simp
      have h4 : 0 ≤ e / (1 + ell) * (ρ (l + 1) - ρ l) := by positivity
      linarith
    · rw [zero_add]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left he (by linarith) ?_) hd0
      have h1 : Real.log (1 + ell) / Real.log 2 ≤ l := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 h)
      rw [div_le_iff₀ (by linarith)] at h1
      calc 1 + ell = Real.exp (Real.log (1 + ell)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (l * Real.log 2) := Real.exp_le_exp.2 h1
        _ = 2 ^ l := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_range_sub, ← sum_filter, sum_const, nsmul_eq_mul]
  have h1 : (((range J).filter fun l => l < l₀).card : ℝ) ≤ l₀ := by
    have : ((range J).filter fun l => l < l₀) ⊆ range l₀ := fun l hl => mem_range.2 (mem_filter.1 hl).2
    have := card_le_card this
    rw [card_range] at this
    exact_mod_cast this
  have h2 := mul_le_mul_of_nonneg_right (h1.trans hl₀') (by linarith : 0 ≤ 2 * X)
  have h3 : e / (1 + ell) * (ρ J - ρ 0) ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith [hρ0 0]) he
  linarith

/-- A finite geometric sum. -/
theorem sum_inv_two_pow_le (J : ℕ) : ∑ l ∈ range J, (1 : ℝ) / 2 ^ l ≤ 2 := by
  have h := sum_geometric_two_le J
  simpa only [one_div, inv_pow] using h

/-- The total time of all scales. Scale `l` runs for `⌈Λ l / a l⌉` steps with the rate `a l = c₃ 2^l / e`. Here `Λ l`
is `Lc` plus the increase of `ρ` at scale `l`, plus `2 ell` at the finest scale `J` and plus `ρ 0 + Lv` at scale
`0`. -/
theorem sum_durations_le {J : ℕ} {ρ : ℕ → ℝ} {e X ell c₃ Lc Lv : ℝ} (hc₃ : 0 < c₃) (he : 0 < e) (hX0 : 0 ≤ X)
    (hell : 0 ≤ ell) (hLc : 0 ≤ Lc) (hLv : 0 ≤ Lv) (hρ0 : ∀ l, 0 ≤ ρ l) (hρ : ∀ l, ρ l ≤ ρ (l + 1))
    (hρJ : ρ J ≤ ell) (hX : ∀ l ≤ J, e / 2 ^ l * ρ l ≤ X) (hJ : ell ≤ 2 ^ J) :
    ∑ l ∈ range (J + 1), ((⌈(Lc + ((if l = J then 2 * ell else ρ (l + 1) - ρ l) +
        (if l = 0 then ρ 0 + Lv else 0))) / (c₃ * 2 ^ l / e)⌉₊ : ℕ) : ℝ) ≤
      (J + 1) + 1 / c₃ * (e * (2 * Lc + 3 + Lv) + X * (5 * (1 + Real.log (1 + ell)))) := by
  have hL0 : 0 ≤ Real.log (1 + ell) := Real.log_nonneg (by linarith)
  set δ : ℕ → ℝ := fun l => (if l = J then 2 * ell else ρ (l + 1) - ρ l) + (if l = 0 then ρ 0 + Lv else 0) with hδ
  have hδ0 : ∀ l, 0 ≤ δ l := by
    intro l
    have h1 := sub_nonneg.2 (hρ l)
    have h2 := add_nonneg (hρ0 0) hLv
    simp only [hδ]
    split_ifs <;> linarith
  have h1 : ∀ l ∈ range (J + 1), ((⌈(Lc + δ l) / (c₃ * 2 ^ l / e)⌉₊ : ℕ) : ℝ) ≤
      1 + 1 / c₃ * (e * Lc * (1 / 2 ^ l) + e / 2 ^ l * δ l) := by
    intro l _
    have h := (Nat.ceil_lt_add_one (div_nonneg (add_nonneg hLc (hδ0 l))
      (by positivity : 0 ≤ c₃ * 2 ^ l / e))).le
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le (J + 1)) (by positivity : 0 ≤ e * Lc)
  have h3 : ∑ l ∈ range (J + 1), e / 2 ^ l * δ l =
      ∑ l ∈ range J, e / 2 ^ l * (ρ (l + 1) - ρ l) + e / 2 ^ J * (2 * ell) + e * (ρ 0 + Lv) := by
    simp only [hδ, mul_add, sum_add_distrib]
    congr 1
    · rw [sum_range_succ, ite_eq_left rfl]
      congr 1
      exact sum_congr rfl fun l hl => by rw [ite_eq_right (mem_range.1 hl).ne]
    · rw [sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos J)) fun l _ hl => by rw [ite_eq_right hl, mul_zero]]
      simp [mul_add]
  have h4 := sum_scales_le he.le hX0 hell hρ0 hρ hρJ fun l hl => hX (l + 1) hl
  have h5 : e / 2 ^ J * (2 * ell) ≤ 2 * e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hJ he.le]
  have h6 : e * ρ 0 ≤ X := by simpa using hX 0 (Nat.zero_le _)
  have h7 : 0 ≤ X * Real.log (1 + ell) := mul_nonneg hX0 hL0
  rw [h3]
  linarith

/-- A constant `Lc` that makes three products with `exp (-Lc)` small. It is the constant part of each duration. -/
theorem exists_Lc {A B C : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ Real.exp (-Lc) * B ≤ A ∧ Real.exp (-Lc) * B ≤ 1 / 2 ∧ Real.exp (-Lc) * C ≤ A := by
  set q := min (min 1 (A / (B + 1))) (min (1 / (2 * (B + 1))) (A / (C + 1))) with hq
  have hq0 : 0 < q := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have h1 : q ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : q ≤ A / (B + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : q ≤ 1 / (2 * (B + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : q ≤ A / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4
  refine ⟨-Real.log q, neg_nonneg.2 (Real.log_nonpos hq0.le h1), ?_, ?_, ?_⟩ <;>
    rw [neg_neg, Real.exp_log hq0] <;> linarith

/-- The duration `⌈Λ/a⌉` gives the factor `exp (−Λ)`. -/
theorem exp_duration_le {a Lam M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    Real.exp (-(a * (⌈Lam / a⌉₊ : ℕ))) * M ≤ Real.exp (-Lam) * M := by
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) hM
  have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (Lam / a)) ha.le
  rwa [mul_div_cancel₀ _ ha.ne'] at h

/-- `n² (b₁/β)^K` is at most `v/(2 C₆)` when `K` is large. -/
theorem phi_zero_le {b₁ β C₆ v : ℝ} {n K : ℕ} (hb₁ : 1 ≤ b₁) (hβ : b₁ < β) (hC₆ : 0 < C₆) (hn : 1 ≤ n) (hv : 0 < v)
    (hv1 : v ≤ 1) (hK : (2 + |Real.log (2 * C₆)|) / Real.log (β / b₁) * (1 + Real.log n + Real.log (1 / v)) ≤ K) :
    C₆ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K) ≤ v / 2 := by
  have hb0 : 0 < b₁ := by linarith
  have hβ0 : 0 < β := by linarith
  have hu : 0 < Real.log (β / b₁) := Real.log_pos ((one_lt_div hb0).2 hβ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hell : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hLv : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div hv).2 hv1)
  rw [div_mul_eq_mul_div, div_le_iff₀ hu] at hK
  have h1 : Real.log (2 * C₆) + 2 * Real.log n + Real.log (1 / v) ≤ K * Real.log (β / b₁) := by
    refine le_trans ?_ hK
    have := le_abs_self (Real.log (2 * C₆))
    have h0 := abs_nonneg (Real.log (2 * C₆))
    nlinarith only [this, mul_nonneg h0 hell, mul_nonneg h0 hLv, hell, hLv]
  have h2 : (b₁ / β) ^ K = Real.exp (-(K * Real.log (β / b₁))) := by
    rw [← Real.exp_log (pow_pos (div_pos hb0 hβ0) K), Real.log_pow, ← inv_div, Real.log_inv]
    congr 1; ring
  have h3 : (b₁ / β) ^ K ≤ Real.exp (-(Real.log (2 * C₆) + 2 * Real.log n + Real.log (1 / v))) := by
    rw [h2]; exact Real.exp_le_exp.2 (neg_le_neg h1)
  have h4 : Real.exp (-(Real.log (2 * C₆) + 2 * Real.log n + Real.log (1 / v))) = v / (2 * C₆ * (n : ℝ) ^ 2) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity),
      show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log hn0]
    field_simp
  rw [h4] at h3
  calc _ ≤ C₆ * ((n : ℝ) ^ 2 * (v / (2 * C₆ * (n : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hC₆.le
    _ = _ := by field_simp

end StrongKDesign.ScaleChain
