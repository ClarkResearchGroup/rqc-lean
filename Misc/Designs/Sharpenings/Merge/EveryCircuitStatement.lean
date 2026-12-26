import Mathlib.Analysis.SpecialFunctions.Log.Base
import Results.Weak.Relative.HigherMoments

/-!
# Weak relative-error `k`-designs on every architecture, with a smaller constant: statement

`RelKDesignSharp` has the hypotheses and the conclusion of `RelKDesign` (`Results/Weak/Relative/HigherMoments.lean`).
The number of windows is `200000 log₂(q) mergeCount k n ε` in place of `4 · 10¹¹ log(q) relCount k n ε`. With
`L = log(2k)`,

* `mergeCount k n ε = k L log(1 + n/L) + log(1/ε)`,
* `relCount k n ε = k min(L, n) + L log n + log(1/ε)`.

`RelKDesign` has the smaller order in `k` and `n`, because there `k` and `log n` enter as a sum. `RelKDesignSharp`
has the smaller constant.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- The number of windows in `RelKDesignSharp`, without its constant: `k L log(1 + n/L) + log(1/ε)` with
`L = log(2k)`. -/
def mergeCount (k n : ℕ) (ε : ℝ) : ℝ :=
  k * Real.log (2 * k) * Real.log (1 + n / Real.log (2 * k)) + Real.log (1 / ε)

/-- **Weak relative-error `k`-designs on every architecture, smaller constant.** Every fixed schedule on `n ≥ 2` sites
of dimension `q ≥ 2` that contains `K ≥ 200000 log₂(q) (k L log(1 + n/L) + log(1/ε))` disjoint windows, where
`L = log(2k)`, is a weak `k`-design with relative error `ε ≤ 1`, for every `k ≥ 1`. A window is a block of consecutive
gates that connects all `n` sites; the gates between the windows are arbitrary. `RelKDesign` has a smaller order in `k`
and `n`, and a larger constant. -/
def RelKDesignSharp : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    200000 * Real.logb 2 q * mergeCount k n ε ≤ K → IsRelativeDesign (circuitLaw q S) k ε

end StrongKDesign

end
