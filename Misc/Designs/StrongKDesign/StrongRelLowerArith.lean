import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic for the linear depth lower bound for strong relative error

This file is about real numbers only and imports only Mathlib.

* `two_mul_pow_lt`: if `r ≥ 4`, `n ≥ 2` and `2 T < n`, then `2 n ((r + 1) / 2)^T (r − 1) < r^n − 1`. The proof is by
  induction on `T`; the step replaces `(n, T)` by `(n + 2, T + 1)`.
* `half_le_of_layer_bound`: if `n ≥ 2`, `q ≥ 2`, `ε ≤ 1` and
  `(2 / (q² + 1))^T ≤ (1 + ε) n (q² − 1) / (q^(2n) − 1)`, then `T ≥ n / 2`.
-/

namespace StrongKDesign

/-- The case `T = 0` of `two_mul_pow_lt`: `2 n (r − 1) < r^n − 1` for `r ≥ 4` and `n ≥ 2`. -/
theorem two_mul_lt_pow_sub_one {r : ℝ} (hr : 4 ≤ r) {n : ℕ} (hn : 2 ≤ n) : 2 * (n : ℝ) * (r - 1) < r ^ n - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    push_cast
    nlinarith only [hr]
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := mul_lt_mul_of_pos_right ih (by linarith only [hr] : 0 < r)
    have h2 : 0 ≤ (r - 1) * (2 * (n : ℝ) * (r - 1) - 1) :=
      mul_nonneg (by linarith only [hr]) (by nlinarith only [hr, hn'])
    push_cast
    rw [pow_succ]
    linarith only [h1, h2]

/-- If `r ≥ 4`, `n ≥ 2` and `2 T < n`, then `2 n ((r + 1) / 2)^T (r − 1) < r^n − 1`. -/
theorem two_mul_pow_lt {r : ℝ} (hr : 4 ≤ r) (T : ℕ) :
    ∀ n : ℕ, 2 ≤ n → 2 * T < n → 2 * (n : ℝ) * ((r + 1) / 2) ^ T * (r - 1) < r ^ n - 1 := by
  have hr1 : 0 < r - 1 := by linarith only [hr]
  induction T with
  | zero =>
    intro n hn _
    simpa using two_mul_lt_pow_sub_one hr hn
  | succ T ih =>
    intro n _ hT
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases Nat.lt_or_ge m 2 with hm | hm
    · obtain rfl : m = 1 := by omega
      obtain rfl : T = 0 := by omega
      have h : 0 < (r - 1) * (r ^ 2 - 2 * r - 2) := mul_pos hr1 (by nlinarith only [hr])
      push_cast
      linarith only [h]
    · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hA : 0 < ((r + 1) / 2) ^ T * (r - 1) := mul_pos (pow_pos (by linarith only [hr]) T) hr1
      have hB : 0 < r ^ m := pow_pos (by linarith only [hr]) m
      have h1 := mul_lt_mul_of_pos_left (ih m hm (by omega)) (by linarith only [hr] : 0 < r + 1)
      have h2 : 0 ≤ ((m : ℝ) - 2) * ((r + 1) * (((r + 1) / 2) ^ T * (r - 1))) :=
        mul_nonneg (by linarith only [hm']) (mul_nonneg (by linarith only [hr]) hA.le)
      have h3 : 0 < r ^ m * (r ^ 2 - r - 1) := mul_pos hB (by nlinarith only [hr])
      push_cast
      rw [pow_succ _ T, pow_add r m 2]
      linarith only [h1, h2, h3, hr]

/-- **Linear depth from the layer bound.** If `n ≥ 2`, `q ≥ 2`, `ε ≤ 1` and
`(2 / (q² + 1))^T ≤ (1 + ε) n (q² − 1) / (q^(2n) − 1)`, then `T ≥ n / 2`. -/
theorem half_le_of_layer_bound {n q T : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (hε : ε ≤ 1)
    (h : (2 / ((q : ℝ) ^ 2 + 1)) ^ T ≤ (1 + ε) * (n * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ (2 * n) - 1))) :
    (n : ℝ) / 2 ≤ T := by
  by_contra hlt
  have hT : 2 * T < n := by
    have h' : 2 * (T : ℝ) < n := by linarith only [not_le.mp hlt]
    exact_mod_cast h'
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : 4 ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  rw [pow_mul] at h
  generalize (q : ℝ) ^ 2 = r at h hr
  have hkey := two_mul_pow_lt hr T n hn hT
  have hr1 : 0 < r + 1 := by linarith only [hr]
  have hs : 0 < ((r + 1) / 2) ^ T := pow_pos (by linarith only [hr]) T
  have hN : 0 ≤ (n : ℝ) * (r - 1) := mul_nonneg n.cast_nonneg (by linarith only [hr])
  have hD : 0 < r ^ n - 1 := by
    have := mul_nonneg hN hs.le
    linarith only [this, hkey]
  have h1 : (2 / (r + 1)) ^ T ≤ 2 * (n * (r - 1) / (r ^ n - 1)) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith only [hε]) (div_nonneg hN hD.le))
  have h2 : ((r + 1) / 2) ^ T * (2 / (r + 1)) ^ T = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ two_ne_zero, div_self hr1.ne', one_pow]
  have h3 := mul_le_mul_of_nonneg_left h1 hs.le
  rw [h2, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hD] at h3
  linarith only [h3, hkey]

end StrongKDesign
