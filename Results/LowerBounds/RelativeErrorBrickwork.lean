import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# Weak designs with relative error from one-dimensional brickwork need depth `k + log (n/ε)`

* `RelBrickworkOrderLower`: the case of the middle cut of `RelCutOrderLower` (`Results/LowerBounds/RelativeError.lean`),
  together with the growth with `n` and `ε` of `WeakDepthErrorLower` (`Results/LowerBounds/GateCount.lean`). The upper
  bound of the same order is `RelBrickworkLinear` (`Results/Weak/Relative/HigherMomentsBrickwork.lean`).
  It is in a file of its own because `chainBrickwork` is defined in `Results/Strong/Relative.lean`, which imports
  `Results/LowerBounds/RelativeError.lean`.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **One-dimensional brickwork: the depth grows linearly in `k`.** If `T` layers of brickwork on the open chain of `n`
sites, with either type of first layer `s`, form a weak `k`-design with relative error `ε`, and `1 ≤ k ≤ q^⌊n/2⌋`, then
`2 (k log (k/(4e)) − log (1 + ε)) ≤ (q⁴ − 1) log (k + 1) (T + 1)`. If moreover `k ≥ 120` and `ε ≤ 1`, then
`T ≥ (k − 1) / (q⁴ − 1) − 1`. The proof counts the gates on the middle edge, which is why `k` is at most `q^⌊n/2⌋`. For
`n ≥ 3`, `k ≥ 2` and `ε ≤ 1/2` the depth is at least of order `k + log (n/ε)`. -/
def RelBrickworkOrderLower : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → k ≤ q ^ (n / 2) →
    IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
      (2 * (k * Real.log (k / (4 * Real.exp 1)) - Real.log (1 + ε)) ≤
        ((q : ℝ) ^ 4 - 1) * Real.log ((k : ℝ) + 1) * ((T : ℝ) + 1)) ∧
      (120 ≤ k → ε ≤ 1 → ((k : ℝ) - 1) / ((q : ℝ) ^ 4 - 1) - 1 ≤ T) ∧
      (3 ≤ n → 2 ≤ k → 0 < ε → ε ≤ 1 / 2 →
        k + Real.log (n / ε) ≤ ((q : ℝ) ^ 4 + 129 + 4 * Real.log ((q : ℝ) ^ 2 + 1)) * ((T : ℝ) + 1))

end StrongKDesign

end
