import Designs.Constants.PairDefect
import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.ConstantBounds
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.ParameterDefs

/-!
# The parameters are valid, and their sizes

`ℓ = 1 + log q`, `L = log (2k)`. All bounds hold for all `q, k ≥ 2`; the worst case is `q = 2`.

## Main results

* `llDelta_bounds`, `llLam_le`, `llRoom`, `llDC_valid`: the conditions of the recursion.
* `llM_le`, `one_div_stepRate_le`, `burnC_le`: the constants that multiply the number of gates. Only these need the
  right power of `k`.
* `llCS_le`, `llCH_le`, `llCD_le`, `one_div_gapG_le`, `three_div_le_one_sub`, `three_div_le_log`: bounds for the
  constants that enter through logarithms.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open StrongDesign SweepColour

variable {q k : ℕ}

/-- `δ` is of order `1/k` and less than `1/4`. -/
theorem llDelta_bounds (hq : 2 ≤ q) (hk : 2 ≤ k) : 9 / (100 * (k : ℝ)) ≤ llDelta q k ∧ llDelta q k < 1 / 4 := by
  sorry

theorem llLam_le (hq : 2 ≤ q) (hk : 2 ≤ k) : stepLam q (llDelta q k) ≤ 9 / 10 := by
  sorry

/-- The rates `b₁ < β` leave room for the weights. -/
theorem llRoom (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) : Room (llDC q k D₀) (llBeta q k) (llB1 q k) := by
  sorry

/-- **The record is valid** at the explicit block scale. -/
theorem llDC_valid (hq : 2 ≤ q) (hk : 2 ≤ k) {D₀ : ℝ} (hD : 1 ≤ D₀) : TreeValid (llDC q k D₀) (llM q k) := by
  sorry

/-- `1 - b₀/b₁` and `1 - b₁/β` are of order `1/k`. -/
theorem three_div_le_one_sub (hq : 2 ≤ q) (hk : 2 ≤ k) :
    3 / (16 * (k : ℝ)) ≤ 1 - llB0 q k / llB1 q k ∧ 3 / (16 * (k : ℝ)) ≤ 1 - llB1 q k / llBeta q k := by
  sorry

/-- `log (b₁/b₀)` and `log (β/b₁)` are of order `1/k`. -/
theorem three_div_le_log (hq : 2 ≤ q) (hk : 2 ≤ k) :
    3 / (16 * (k : ℝ)) ≤ Real.log (llB1 q k / llB0 q k) ∧ 3 / (16 * (k : ℝ)) ≤ Real.log (llBeta q k / llB1 q k) := by
  sorry

theorem one_div_gapG_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    1 / gapG (llDC q k D₀) (llBeta q k) ≤ 200 * k / 9 := by
  sorry

theorem llCS_le (hq : 2 ≤ q) (hk : 2 ≤ k) : llCS q k ≤ 3 * 10 ^ 6 * ((k : ℝ) ^ 4 * (1 + Real.log q)) := by
  sorry

theorem llCH_le (hq : 2 ≤ q) (hk : 2 ≤ k) : llCH q k ≤ 3 * 10 ^ 4 * ((k : ℝ) ^ 3 * (1 + Real.log q)) := by
  sorry

theorem llCD_le (hq : 2 ≤ q) (hk : 2 ≤ k) : llCD q k ≤ 2 ^ 28 * ((k : ℝ) ^ 3 * (1 + Real.log q) ^ 2) := by
  sorry

/-- **The block scale** is of order `log (2k)`. -/
theorem llM_le (hq : 2 ≤ q) (hk : 2 ≤ k) : (llM q k : ℝ) ≤ 70 * (1 + Real.log q) * Real.log (2 * k) := by
  sorry

/-- **The rate** is at least of order `1/(k log (2k))`. -/
theorem one_div_stepRate_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    1 / stepRate (llDC q k D₀) (llBeta q k) ≤ 4 * 10 ^ 7 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k)) := by
  sorry

/-- **The waiting time** for the weights is of order `k log (2k)`. -/
theorem burnC_le (hq : 2 ≤ q) (hk : 2 ≤ k) (D₀ : ℝ) :
    burnC (llDC q k D₀) (llBeta q k) ≤ 300 * (k * Real.log (2 * k)) := by
  sorry

end StrongKDesign.ScaleChain

end
