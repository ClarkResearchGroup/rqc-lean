import Designs.Weak.Relative.HigherMoments.Merging.Count
import Designs.Weak.Relative.HigherMoments.Merging.InitialCost

/-!
# The start cost and the number of windows: elementary inequalities

The counts in this folder have the form `k L log (1 + n / L) + log (1 / ε)` with `L = log (2 k)`.

## Main results

* `relKappa_log_le`: the logarithm of the index bound `relKappa q k` is at most a constant, which depends on `q`,
  times `k L`.
* `le_two_mul_log`, `one_add_log_le`: `n ≤ 2 L log (1 + n / L)` for `n ≤ L`, and `1 + log n ≤ 3 L log (1 + n / L)`.
-/

noncomputable section

namespace StrongKDesign

/-- The logarithm of `relKappa q k` is at most a constant, which depends only on `q`, times `k log (2 k)`. -/
theorem relKappa_log_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    1 + Real.log (relKappa q k) ≤ (34 + 4 * (Real.log q / Real.log 2)) * (k * Real.log (2 * k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log two_pos (by linarith only [hk1])
  have h2 : Real.log q ≤ Real.log q / Real.log 2 * Real.log (2 * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left hL (Real.log_natCast_nonneg q)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * k)
  linarith only [log_relKappa_le hq hk, h3]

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

end StrongKDesign

end
