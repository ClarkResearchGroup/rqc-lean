import Results.Weak.Relative.HigherMoments

/-!
# Relative-error `k`-designs: inequalities for the counts

The theorems on weak relative-error `k`-designs have counts in terms of
`relCount k n ε = k min(L, n) + L log n + log (1 / ε)` with `L = log (2 k)`. This file collects the elementary
inequalities that turn the number of steps of the iteration into this form.

## Main results

* `mul_min_log_nonneg`, `log_two_mul_mul_log_nonneg`: the summands are nonnegative.
* `log_two_mul_le_mul_min`, `natCast_le_two_mul_mul_min`: `L ≤ k min(L, n)` and `k ≤ 2 k min(L, n)`.
* `log_mul_one_add_log_le_relCount`: `L (1 + log n)` is at most the count.

**Proof idea.** All of them follow from `L ≥ log 2` and `log x ≤ x - 1`; for instance
`L = log 2 + log k ≤ k`, which gives `L ≤ k n`.
-/

noncomputable section

namespace StrongKDesign

/-! ## The number `log (2 k)` -/

/-- For `k ≥ 1` the number `L = log (2 k)` is at least `log 2`. -/
theorem log_two_le_log_two_mul {k : ℕ} (hk : 1 ≤ k) : Real.log 2 ≤ Real.log (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.log_le_log two_pos (by linarith only [hk1])

/-- For `k ≥ 1` the number `L = log (2 k)` is positive. -/
theorem log_two_mul_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.log (2 * k) :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_log_two_mul hk)

/-- For `k ≥ 1` the number `L = log (2 k)` is at most `k`. -/
theorem log_two_mul_le_natCast {k : ℕ} (hk : 1 ≤ k) : Real.log (2 * k) ≤ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos hk0
  rw [Real.log_mul two_ne_zero hk0.ne']
  linarith only [h, Real.log_two_lt_d9]

/-! ## The summands of `relCount` -/

/-- The first summand of `relCount k n ε` is nonnegative. -/
theorem mul_min_log_nonneg (k n : ℕ) : (0 : ℝ) ≤ k * min (Real.log (2 * k)) n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact mul_nonneg (Nat.cast_nonneg k) (le_min (log_two_mul_pos hk).le (Nat.cast_nonneg n))

/-- The second summand of `relCount k n ε` is nonnegative. -/
theorem log_two_mul_mul_log_nonneg (k n : ℕ) : 0 ≤ Real.log (2 * k) * Real.log n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact mul_nonneg (log_two_mul_pos hk).le (Real.log_natCast_nonneg n)

/-- `L ≤ k min(L, n)` for `L = log (2 k)`. -/
theorem log_two_mul_le_mul_min {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Real.log (2 * k) ≤ k * min (Real.log (2 * k)) n := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total (Real.log (2 * k)) n with h | h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left (log_two_mul_pos hk).le hk1
  · rw [min_eq_right h]
    exact (log_two_mul_le_natCast hk).trans (le_mul_of_one_le_right (Nat.cast_nonneg k) hn1)

/-- `k ≤ 2 k min(L, n)` for `L = log (2 k)`. -/
theorem natCast_le_two_mul_mul_min {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (k : ℝ) ≤ 2 * (k * min (Real.log (2 * k)) n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL := log_two_le_log_two_mul hk
  have h1 : 1 / 2 ≤ min (Real.log (2 * k)) (n : ℝ) :=
    le_min (by linarith only [hL, Real.log_two_gt_d9]) (by linarith only [hn1])
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h2]

/-- `L (1 + log n) ≤ relCount k n ε` for `L = log (2 k)`. -/
theorem log_mul_one_add_log_le_relCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * k) * (1 + Real.log n) ≤ relCount k n ε := by
  have h1 := log_two_mul_le_mul_min hk hn
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  rw [relCount, mul_add, mul_one]
  linarith only [h1, h2]

end StrongKDesign

end
