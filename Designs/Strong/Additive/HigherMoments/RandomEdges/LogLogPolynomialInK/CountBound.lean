import Designs.Strong.Additive.HigherMoments.RandomEdges.PolynomialInK.CountBound
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Parameters

/-!
# The number of gates

The target error `θ` enters through `β = θ²/(2 (4k + 2)²)`, the relative entropy `v = β²/16` and the prefactor
`D₀ = max 4 (64 k²/β²)`. All three have logarithms of order `log (2k/θ)`.

## Main results

* `levLc_le`, `cutC_le`: the constants that depend on `D₀` are of order `log (2k/θ)` and `k log (2k/θ)`.
* `two_mul_llTail_le`: twice the number of gates after the seed is at most
  `randomEdgeLogLogC q · k log(2k) ((1 + log(1 + log n)) X/256 + (E/c) log(2k/θ))`, if `n ≥ 4 llK`.
* `polyC_mul_rowA_le_of_lt`: for `n < 4 llK` the count of `RandomEdgeSharpDesign` has the same bound, since there
  `log n` is of order `log (2k/θ)`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open StrongDesign SweepColour

variable {q k : ℕ} {θ : ℝ}

theorem levLc_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    levLc (llDC q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))) (llBeta q k) (llB1 q k) ≤
      500 * (1 + Real.log q) ^ 2 * Real.log (2 * k / θ) := by
  sorry

theorem cutC_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) :
    cutC (llDC q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))) (llBeta q k) (llB1 q k) ≤
      4000 * (1 + Real.log q) ^ 2 * (k * Real.log (2 * k / θ)) := by
  sorry

/-- **The gates after the seed.** `X` bounds `E/c`; in the application it is `256` times a 2-design count. -/
theorem two_mul_llTail_le (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {E c n : ℕ} (hn : 3 ≤ n)
    (hc1 : 1 ≤ c) (hcE : c ≤ E) {X : ℝ} (hX : (E : ℝ) / c ≤ X) :
    2 * (llTail q k E c n X (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) : ℝ) ≤
      randomEdgeLogLogC q * (k * Real.log (2 * k) *
        ((1 + Real.log (1 + Real.log n)) * (X / 256) + (E : ℝ) / c * Real.log (2 * k / θ))) := by
  sorry

/-- **Few sites.** -/
theorem polyC_mul_rowA_le_of_lt (hq : 2 ≤ q) (hk : 2 ≤ k) (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {n : ℕ} (hn : 2 ≤ n)
    (hK : n < 4 * llK q k (llD0 k (θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)))
      ((θ ^ 2 / (2 * (4 * (k : ℝ) + 2) ^ 2)) ^ 2 / 16) n) :
    randomEdgePolyC q * rowA k n θ ≤
      randomEdgeLogLogC q * (k * Real.log (2 * k) * Real.log (2 * k / θ)) := by
  sorry

end StrongKDesign.ScaleChain

end
