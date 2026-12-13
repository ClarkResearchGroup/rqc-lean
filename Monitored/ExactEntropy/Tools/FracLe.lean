import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# An elementary bound on `η / (1 - η)`

`Main.Main_frac_le`: `η / (1 - η) ≤ η + 1.1 η²` for `η ≤ 1/11`.
-/

namespace Main

/-- `η/(1−η) ≤ η + 1.1 η²` for `η ≤ 1/11`. -/
theorem Main_frac_le (η : ℝ) (h : η ≤ 1 / 11) : η / (1 - η) ≤ η + 1.1 * η ^ 2 := by
  have h1 : 0 < 1 - η := by linarith
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg η) (by linarith : (0:ℝ) ≤ 0.1 - 1.1 * η)]

end Main
