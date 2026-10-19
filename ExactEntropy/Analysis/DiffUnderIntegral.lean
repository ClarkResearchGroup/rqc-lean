import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Domination bounds for differentiating `n ↦ E Σ yᵢⁿ` under the integral at `n = 1`

For `0 < y ≤ R` and `x ∈ (1/2, 3/2)`: `|y^x log y| ≤ 2 + R² R` (`hfd_bound_deriv`) and
`|y^x| ≤ 1 + R²` (`hfd_bound_val`).  These are the integrable majorants used with
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` in `Walk/Moments.lean`.
-/

namespace HFDischarge


/-- `|y^x log y| ≤ 2 + R^2 R` for `0 < y ≤ R`, `x ∈ (1/2, 3/2)`. -/
theorem hfd_bound_deriv {y R x : ℝ} (hy : 0 < y) (hyR : y ≤ R) (hx : x ∈ Set.Ioo (1/2 : ℝ) (3/2)) :
    |y ^ x * Real.log y| ≤ 2 + R ^ (2 : ℝ) * R := by
  obtain ⟨hx1, hx2⟩ := hx
  have hR0 : 0 ≤ R ^ (2 : ℝ) * R := by
    have : 0 < R := lt_of_lt_of_le hy hyR
    positivity
  rcases le_or_gt y 1 with h1 | h1
  · -- `y ≤ 1`: `y^x ≤ y^{1/2}` and `|log y · y^{1/2}| < 2`
    have hle : y ^ x ≤ y ^ (1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy h1 hx1.le
    have hlt := Real.abs_log_mul_self_rpow_lt y (1/2) hy h1 (by norm_num)
    have hpos : 0 ≤ y ^ x := (Real.rpow_pos_of_pos hy x).le
    calc |y ^ x * Real.log y| = y ^ x * |Real.log y| := by
          rw [abs_mul, abs_of_nonneg hpos]
      _ ≤ y ^ (1/2 : ℝ) * |Real.log y| := by gcongr
      _ = |Real.log y * y ^ (1/2 : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_pos_of_pos hy _).le, mul_comm]
      _ ≤ 2 := by norm_num at hlt ⊢; linarith
      _ ≤ 2 + R ^ (2 : ℝ) * R := by linarith
  · -- `y > 1`: `y^x ≤ y^2 ≤ R^2`, `0 ≤ log y ≤ y ≤ R`
    have hlog0 : 0 ≤ Real.log y := Real.log_nonneg h1.le
    have hlogy : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
    have hle : y ^ x ≤ y ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have hle2 : y ^ (2 : ℝ) ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow hy.le hyR (by norm_num)
    have hpos : 0 ≤ y ^ x := (Real.rpow_pos_of_pos hy x).le
    rw [abs_of_nonneg (mul_nonneg hpos hlog0)]
    calc y ^ x * Real.log y ≤ R ^ (2 : ℝ) * R := by
          apply mul_le_mul (hle.trans hle2) (hlogy.trans hyR) hlog0 (Real.rpow_nonneg (hy.le.trans hyR) _)
      _ ≤ 2 + R ^ (2 : ℝ) * R := by linarith

/-- `|y^x| ≤ 1 + R^2` for `0 < y ≤ R`, `x ∈ (1/2, 3/2)`. -/
theorem hfd_bound_val {y R x : ℝ} (hy : 0 < y) (hyR : y ≤ R) (hx : x ∈ Set.Ioo (1/2 : ℝ) (3/2)) :
    |y ^ x| ≤ 1 + R ^ (2 : ℝ) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hpos : 0 ≤ y ^ x := (Real.rpow_pos_of_pos hy x).le
  have hR2 : 0 ≤ R ^ (2 : ℝ) := Real.rpow_nonneg (hy.le.trans hyR) _
  rw [abs_of_nonneg hpos]
  rcases le_or_gt y 1 with h1 | h1
  · have : y ^ x ≤ 1 := Real.rpow_le_one hy.le h1 (by linarith)
    linarith
  · have hle : y ^ x ≤ y ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have hle2 : y ^ (2 : ℝ) ≤ R ^ (2 : ℝ) := Real.rpow_le_rpow hy.le hyR (by norm_num)
    linarith


end HFDischarge

#print axioms HFDischarge.hfd_bound_deriv
#print axioms HFDischarge.hfd_bound_val
