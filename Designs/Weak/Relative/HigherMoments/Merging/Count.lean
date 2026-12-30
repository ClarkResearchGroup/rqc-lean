import Results.Weak.Relative.HigherMoments

/-!
# Relative-error `k`-designs: inequalities for the counts

The theorems on weak relative-error `k`-designs have counts in terms of
`relCount k n ε = k min(L, n) + L log n + log (1 / ε)` with `L = log (2 k)`. This file collects the elementary
inequalities that turn the number of steps of the iteration into this form.

## Main results

* `mul_min_log_nonneg`, `log_two_mul_mul_log_nonneg`, `relCount_nonneg`: the summands and the count are nonnegative.
* `log_two_mul_le_mul_min`, `natCast_le_two_mul_mul_min`: `L ≤ k min(L, n)` and `k ≤ 2 k min(L, n)`.
* `mul_min_le_relCount`, `log_mul_one_add_log_le_relCount`: `k min(L, n)` and `L (1 + log n)` are at most the count.
* **`singleScale_count_le`**: the number of steps `log q · k min(L, n) / r + L (1 + log n) / r + log (1 / ε) / r` for a
  single rate `r` is at most `3 log(q) relCount k n ε / r`.
* `le_two_mul_log`, `one_add_log_le`: `n ≤ 2 L log (1 + n / L)` for `n ≤ L`, and `1 + log n ≤ 3 L log (1 + n / L)`.

**Proof idea.** All of them follow from `L ≥ log 2`, `log q ≥ log 2` and `log x ≤ x - 1`; for instance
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

/-- The first summand is at most `relCount k n ε`. -/
theorem mul_min_le_relCount (k n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    k * min (Real.log (2 * k)) n ≤ relCount k n ε := by
  have h1 := log_two_mul_mul_log_nonneg k n
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  rw [relCount]
  linarith only [h1, h2]

/-- The count `relCount k n ε` is nonnegative. -/
theorem relCount_nonneg (k n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 ≤ relCount k n ε :=
  (mul_min_log_nonneg k n).trans (mul_min_le_relCount k n hε hε1)

/-- `L (1 + log n) ≤ relCount k n ε` for `L = log (2 k)`. -/
theorem log_mul_one_add_log_le_relCount {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (2 * k) * (1 + Real.log n) ≤ relCount k n ε := by
  have h1 := log_two_mul_le_mul_min hk hn
  have h2 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  rw [relCount, mul_add, mul_one]
  linarith only [h1, h2]

/-- **The number of steps for a single rate `r`.** The time bound of a single scale is `(1 + log n) / r`
(`RateScales.single`), and the number of steps in this case is at most `3 log(q) relCount k n ε / r`. -/
theorem singleScale_count_le {q k n : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 1 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : 0 < r) :
    Real.log q * (k * min (Real.log (2 * k)) n) / r +
      Real.log (2 * k) * ((((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / r)) + Real.log (1 / ε) / r ≤
      3 * (Real.log q * relCount k n ε) / r := by
  have h1 := log_two_mul_le_mul_min hk hn
  have h2 := mul_min_log_nonneg k n
  have h3 := log_two_mul_mul_log_nonneg k n
  have h4 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rwa [one_le_div hε])
  have hlq : 1 / 2 ≤ Real.log q := by
    have h : Real.log 2 ≤ Real.log q := Real.log_le_log two_pos (by exact_mod_cast hq)
    linarith only [h, Real.log_two_gt_d9]
  rw [relCount]
  generalize (k : ℝ) * min (Real.log (2 * k)) n = M at *
  generalize Real.log (1 / ε) = E at *
  have e : Real.log q * M / r + Real.log (2 * k) * ((((0 : ℕ) : ℝ) + 1) * ((1 + Real.log n) / r)) + E / r =
      (Real.log q * M + (Real.log (2 * k) + Real.log (2 * k) * Real.log n) + E) / r := by
    rw [Nat.cast_zero]
    ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hr.le
  generalize Real.log (2 * k) * Real.log n = B at *
  have h5 := mul_le_mul_of_nonneg_right hlq h2
  have h6 := mul_le_mul_of_nonneg_right hlq h3
  have h7 := mul_le_mul_of_nonneg_right hlq h4
  linarith only [h1, h2, h3, h4, h5, h6, h7]

/-! ## The number `L log (1 + n / L)` -/

/-- `n ≤ 2 L log (1 + n / L)` for `n ≤ L`. -/
theorem le_two_mul_log {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hxL : x ≤ L) : x ≤ 2 * (L * Real.log (1 + x / L)) := by
  have h0 : 0 ≤ x / L := div_nonneg hx hL.le
  have h1 : x / L ≤ 1 := (div_le_one hL).2 hxL
  have h2 := Real.one_sub_inv_le_log_of_pos (by linarith only [h0] : 0 < 1 + x / L)
  have h3 : x / L / 2 ≤ 1 - (1 + x / L)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ (by linarith only [h0])]
    nlinarith only [h0, h1, mul_nonneg h0 (sub_nonneg.2 h1)]
  have h4 := mul_le_mul_of_nonneg_left (h3.trans h2) hL.le
  have h5 : L * (x / L / 2) = x / 2 := by field_simp
  linarith only [h4, h5]

/-- `1 + log n ≤ 3 L log (1 + n / L)` for `n ≥ 1` and `L = log (2 k)`. -/
theorem one_add_log_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    1 + Real.log n ≤ 3 * (Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k))) := by
  have hL2 := log_two_le_log_two_mul hk
  have hlog2 := Real.log_two_gt_d9
  generalize Real.log (2 * k) = L at *
  have hL : 0 < L := by linarith only [hL2, hlog2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_le_sub_one_of_pos hn0
  rcases le_total (n : ℝ) L with h | h
  · have h2 := le_two_mul_log hL hn0.le h
    linarith only [h1, h2, hn0]
  · have h2 : 1 ≤ n / L := (one_le_div hL).2 h
    have h3 : Real.log 2 ≤ Real.log (1 + n / L) := Real.log_le_log two_pos (by linarith only [h2])
    have h4 : Real.log (n / L) ≤ Real.log (1 + n / L) :=
      Real.log_le_log (by linarith only [h2]) (by linarith only [])
    rw [Real.log_div hn0.ne' hL.ne'] at h4
    have h5 := Real.log_le_sub_one_of_pos hL
    generalize Real.log (1 + n / L) = M at *
    nlinarith only [h3, h4, h5, hL2, hlog2, mul_nonneg (sub_nonneg.2 hL2) (sub_nonneg.2 h3)]

/-- `relCount` for at most three sites. -/
theorem relCount_le_of_le_three {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hn3 : n ≤ 3) (ε : ℝ) :
    relCount k n ε ≤ 5 * k + Real.log (1 / ε) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn3' : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
  have h1 : k * min (Real.log (2 * k)) n ≤ k * 3 :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hn3') hk0
  have h2 : Real.log n ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)
    linarith only [h, hn3']
  have h3 := mul_le_mul (log_two_mul_le_natCast hk) h2 (Real.log_natCast_nonneg n) hk0
  unfold relCount
  linarith only [h1, h3]

end StrongKDesign

end
