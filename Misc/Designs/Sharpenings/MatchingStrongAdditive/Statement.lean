import Designs.Model.MatchingStatement
import Results.Definitions.CoherentDesigns
import Results.Definitions.ScheduleLaw

/-!
# Strong `k`-designs from random perfect matchings: the coefficient of `log n` does not depend on `k` (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`).

* `MatchingStrongAddSharp`: with `u = 2/(q² + 1)`,
  `(1 + η) (2/log (2 - u) + 1/log (1/u)) log n + C k log(2k) (k + log(1/ε))` independent uniformly random perfect matchings, with
  independent Haar gates on the pairs, form a coherent `k`-design with additive error `ε`. The queries may be to `U, Uᵀ, U†, Ū`,
  adaptively and in superposition. The constant `C` depends on `q` and `η > 0` only and is not explicit. For qubits the
  coefficient of `log n` is `2/log (8/5) + 1/log (5/2) = 5.35`, for every `k`.

`MatchingDesign` (`Results/Strong/Additive/HigherMoments/Matchings.lean`) has `C k log(2k) log(2nk/ε)` layers. It is the smaller
number when `k` is large compared with `log n`. For fixed `k` and large `n` the number here is smaller.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsCoherentDesign scheduleLaw)

/-- **Coherent `k`-designs from random perfect matchings, with a coefficient of `log n` that does not depend on `k`.** For `q ≥ 2`
and `η > 0` there is a constant `C` such that for all `k ≥ 2`, even `n` and `ε ≤ 1`,
`(1 + η) (2/log (2 - 2/(q² + 1)) + 1/log ((q² + 1)/2)) log n + C k log(2k) (k + log(1/ε))` layers suffice. -/
def MatchingStrongAddSharp : Prop :=
  ∀ (q : ℕ) (η : ℝ), 2 ≤ q → 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ (k n T : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → Even n → 0 < ε → ε ≤ 1 →
      (1 + η) * ((2 / Real.log (2 - 2 / ((q : ℝ) ^ 2 + 1)) + 1 / Real.log (((q : ℝ) ^ 2 + 1) / 2)) * Real.log n) +
          C * (k * Real.log (2 * k) * (k + Real.log (1 / ε))) ≤ T →
        IsCoherentDesign (scheduleLaw q (matchingSchedule n T)) k ε

end StrongKDesign

end
