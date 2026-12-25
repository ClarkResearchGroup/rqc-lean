import Mathlib.Analysis.SpecialFunctions.Log.Base
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# Weak relative-error `k`-designs from one-dimensional brickwork: statement

`RelKDesignBrickwork`: the depth is `2 log (n / ε) / log ((q² + 1) / 4)` plus a number that depends only on `k` and `q`.
So the coefficient of `log (n / ε)` does not depend on `k`. The lower bound for `k = 2` has the coefficient
`1 / log ((q² + 1) / (2 q))` (`RelativeDesignBrickwork1D` in `Results/Weak/Relative/SecondMoments.lean`). The ratio of the
two is 1.11 for `q = 3` and tends to `1` as `q → ∞`. For qubits the coefficient here is `2 / log (10 / 9) ≈ 19`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- The rate per layer of brickwork: `log ((q² + 1) / 4)` for `q ≥ 3`, and `log (10 / 9)` for qubits. -/
def brickworkRate (q : ℕ) : ℝ := if q = 2 then Real.log (10 / 9) else Real.log (((q : ℝ) ^ 2 + 1) / 4)

/-- The cost of one additional block at the start, `Λ = (34 + 4 log₂ q) k log (2 k)`. -/
def brickworkStart (q k : ℕ) : ℝ := (34 + 4 * Real.logb 2 q) * (k * Real.log (2 * k))

/-- **Weak relative-error `k`-designs from one-dimensional brickwork**, for either first layer `s`, in depth
`2 (log n + log (1/ε)) / brickworkRate q + 40000 Λ (1 + log Λ)` with `Λ = (34 + 4 log₂ q) k log (2 k)`. -/
def RelKDesignBrickwork : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    2 * (Real.log n + Real.log (1 / ε)) / brickworkRate q +
      40000 * brickworkStart q k * (1 + Real.log (brickworkStart q k)) ≤ T →
    IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

end StrongKDesign

end
