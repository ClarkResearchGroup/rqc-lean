import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `√(log cosh)` is subadditive; the scalar S-divergence is a squared metric

Let `g = log ∘ cosh`. From `cosh (a + b) = cosh a cosh b (1 + tanh a tanh b)`, `log (1 + x) ≤ x` and
`tanh² r ≤ 2 log cosh r` (that is, `1 - 1/c² ≤ log c²` for `c = cosh r`) one gets
`g (a + b) ≤ (√(g a) + √(g b))²` for all real `a, b`.

The scalar S-divergence `sdivReal x y = log ((x + y)/2) - (log x + log y)/2` (Sra, arXiv 1110.1773) equals
`log cosh ((log x - log y)/2)` for `x, y > 0`, so its square root satisfies the triangle inequality on `(0, ∞)`.

## Main results

* `Rqc.log_cosh_nonneg`, `Rqc.log_cosh_le_log_cosh` (monotone on `[0, ∞)`, via `|a| ≤ |b|`),
  `Rqc.sq_sinh_div_cosh_le` (`tanh² r ≤ 2 log cosh r`).
* `Rqc.sqrt_log_cosh_add_le : √(log (cosh (a + b))) ≤ √(log (cosh a)) + √(log (cosh b))`.
* `Rqc.sdivReal`, `Rqc.sdivReal_eq_log_cosh`, `Rqc.sdivReal_nonneg`, `Rqc.sdivReal_comm`, `Rqc.sdivReal_self`.
* `Rqc.sqrt_sdivReal_triangle : √(sdivReal x z) ≤ √(sdivReal x y) + √(sdivReal y z)` for `x, y, z > 0`.
-/

namespace Rqc

open Real

theorem log_cosh_nonneg (a : ℝ) : 0 ≤ Real.log (Real.cosh a) :=
  Real.log_nonneg (Real.one_le_cosh a)

/-- `log cosh` is monotone in `|a|`, in particular on `[0, ∞)`. -/
theorem log_cosh_le_log_cosh {a b : ℝ} (h : |a| ≤ |b|) : Real.log (Real.cosh a) ≤ Real.log (Real.cosh b) :=
  Real.log_le_log (Real.cosh_pos a) (Real.cosh_le_cosh.2 h)

/-- `tanh² r ≤ 2 log cosh r`. -/
theorem sq_sinh_div_cosh_le (r : ℝ) : (Real.sinh r / Real.cosh r) ^ 2 ≤ 2 * Real.log (Real.cosh r) := by
  have hc := Real.cosh_pos r
  have ht : 0 < Real.cosh r ^ 2 := by positivity
  have key := Real.one_sub_inv_le_log_of_pos ht
  rw [Real.log_pow] at key
  have hs : Real.sinh r ^ 2 = Real.cosh r ^ 2 - 1 := by rw [Real.cosh_sq]; ring
  rw [div_pow, hs]
  calc (Real.cosh r ^ 2 - 1) / Real.cosh r ^ 2 = 1 - (Real.cosh r ^ 2)⁻¹ := by field_simp
    _ ≤ _ := by push_cast at key; linarith

/-- **Subadditivity of `√(log cosh)`**, on all of `ℝ`. -/
theorem sqrt_log_cosh_add_le (a b : ℝ) :
    √(Real.log (Real.cosh (a + b))) ≤ √(Real.log (Real.cosh a)) + √(Real.log (Real.cosh b)) := by
  have ca := Real.cosh_pos a
  have cb := Real.cosh_pos b
  set A := √(Real.log (Real.cosh a))
  set B := √(Real.log (Real.cosh b))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = Real.log (Real.cosh a) := Real.sq_sqrt (log_cosh_nonneg a)
  have hB2 : B ^ 2 = Real.log (Real.cosh b) := Real.sq_sqrt (log_cosh_nonneg b)
  set ta := Real.sinh a / Real.cosh a
  set tb := Real.sinh b / Real.cosh b
  -- `log cosh (a + b) ≤ log cosh a + log cosh b + tanh a tanh b`
  set q := Real.cosh (a + b) / (Real.cosh a * Real.cosh b)
  have hq : 0 < q := div_pos (Real.cosh_pos _) (mul_pos ca cb)
  have hcq : Real.cosh (a + b) = Real.cosh a * Real.cosh b * q := by
    simp only [q]; field_simp
  have hq1 : q - 1 = ta * tb := by
    simp only [q, ta, tb]; rw [Real.cosh_add]; field_simp; ring
  have h1 : Real.log (Real.cosh (a + b)) ≤ Real.log (Real.cosh a) + Real.log (Real.cosh b) + ta * tb := by
    rw [hcq, Real.log_mul (mul_pos ca cb).ne' hq.ne', Real.log_mul ca.ne' cb.ne', ← hq1]
    linarith [Real.log_le_sub_one_of_pos hq]
  -- `tanh a tanh b ≤ 2 √(log cosh a) √(log cosh b)`
  have hta : |ta| ≤ √2 * A := by
    have := Real.abs_le_sqrt (le_trans (sq_sinh_div_cosh_le a) (le_of_eq (by rw [← hA2])) :
      ta ^ 2 ≤ 2 * A ^ 2)
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hA] at this
  have htb : |tb| ≤ √2 * B := by
    have := Real.abs_le_sqrt (le_trans (sq_sinh_div_cosh_le b) (le_of_eq (by rw [← hB2])) :
      tb ^ 2 ≤ 2 * B ^ 2)
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hB] at this
  have h2 : ta * tb ≤ 2 * A * B := by
    have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc ta * tb ≤ |ta| * |tb| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (√2 * A) * (√2 * B) := mul_le_mul hta htb (abs_nonneg _) (by positivity)
      _ = 2 * A * B := by rw [mul_mul_mul_comm, h22]; ring
  have h3 : Real.log (Real.cosh (a + b)) ≤ (A + B) ^ 2 := by nlinarith
  calc √(Real.log (Real.cosh (a + b))) ≤ √((A + B) ^ 2) := Real.sqrt_le_sqrt h3
    _ = A + B := Real.sqrt_sq (add_nonneg hA hB)

/-- The scalar S-divergence `log ((x + y)/2) - (log x + log y)/2`. -/
noncomputable def sdivReal (x y : ℝ) : ℝ :=
  Real.log ((x + y) / 2) - (Real.log x + Real.log y) / 2

theorem sdivReal_comm (x y : ℝ) : sdivReal x y = sdivReal y x := by
  unfold sdivReal; rw [add_comm x y, add_comm (Real.log x)]

theorem sdivReal_self (x : ℝ) : sdivReal x x = 0 := by
  unfold sdivReal; rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero]; ring

theorem sdivReal_eq_log_cosh {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    sdivReal x y = Real.log (Real.cosh ((Real.log x - Real.log y) / 2)) := by
  unfold sdivReal
  set u := Real.log x
  set v := Real.log y
  have hxu : x = Real.exp u := (Real.exp_log hx).symm
  have hyv : y = Real.exp v := (Real.exp_log hy).symm
  have hsum : (x + y) / 2 = Real.exp ((u + v) / 2) * Real.cosh ((u - v) / 2) := by
    rw [Real.cosh_eq, hxu, hyv, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
  rw [hsum, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  ring

theorem sdivReal_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ sdivReal x y := by
  rw [sdivReal_eq_log_cosh hx hy]; exact log_cosh_nonneg _

/-- **Triangle inequality** for `√sdivReal` on `(0, ∞)` (Sra, Lemma 3.4). -/
theorem sqrt_sdivReal_triangle {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    √(sdivReal x z) ≤ √(sdivReal x y) + √(sdivReal y z) := by
  rw [sdivReal_eq_log_cosh hx hz, sdivReal_eq_log_cosh hx hy, sdivReal_eq_log_cosh hy hz]
  have := sqrt_log_cosh_add_le ((Real.log x - Real.log y) / 2) ((Real.log y - Real.log z) / 2)
  rwa [← add_div, sub_add_sub_cancel] at this

end Rqc
