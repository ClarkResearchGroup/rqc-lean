import Designs.Model.AllToAllStatement
import Results.Definitions.AdditiveError
import Results.Definitions.Laws

/-!
# Weak `k`-designs from random pairs of sites: the leading term does not depend on `k` (statements)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`). The number of gates has the leading
term of the case `k = 2`; `k` enters only through the term `C n k² log(2k)`. The constant `C` depends on `q` only and is not
explicit.

* `RelPairsSharp`: relative error `ε`, `n log n / (2 (1 - u)) + C n (k² log(2k) + log (1/ε))` gates with `u = 2/(q² + 1)`. For
  qubits the coefficient of `n log n` is `5/6`. By `RelativeDesignPairsLowerCount`
  (`Results/LowerBounds/WeakRelativeError.lean`) it cannot be smaller for any `k ≥ 2`.
* `AddPairsSharp`: additive error `ε` for `k` parallel queries to `U`, half of this leading term. For qubits the coefficient of
  `n log n` is `5/12`. By `RandomGatesWeakAdditiveSharp` (`Misc/Designs/SummaryTables/Constants.lean`, also for parallel
  queries) it cannot be smaller for any `k ≥ 2`.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsRelativeDesign DiamondLe randomEdgeLaw)

/-- **Relative error.** For `q ≥ 2` there is a constant `C` such that for `k ≥ 1`, `n ≥ 2` and `0 < ε ≤ 1`,
`n log n / (2 (1 - 2/(q² + 1))) + C n (k² log(2k) + log (1/ε))` independent Haar gates on uniformly random pairs of the `n`
sites form a weak `k`-design with relative error `ε`. -/
def RelPairsSharp : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (k n T : ℕ) (ε : ℝ), 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    1 / (2 * (1 - 2 / ((q : ℝ) ^ 2 + 1))) * (n * Real.log n) +
        C * n * (k ^ 2 * Real.log (2 * k) + Real.log (1 / ε)) ≤ T →
      IsRelativeDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Additive error, parallel queries.** For `q ≥ 2` there is a constant `C` such that for `k ≥ 1`, `n ≥ 2` and `0 < ε ≤ 1`,
after `n log n / (4 (1 - 2/(q² + 1))) + C n (k² log(2k) + log (1/ε))` independent Haar gates on uniformly random pairs of the
`n` sites the `k`-copy channel is within `ε` of the Haar one in diamond norm. -/
def AddPairsSharp : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (k n T : ℕ) (ε : ℝ), 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    1 / (4 * (1 - 2 / ((q : ℝ) ^ 2 + 1))) * (n * Real.log n) +
        C * n * (k ^ 2 * Real.log (2 * k) + Real.log (1 / ε)) ≤ T →
      DiamondLe (randomEdgeLaw q (unifW n) T) (fun _ : Fin k => .fwd) ε

end StrongKDesign

end
