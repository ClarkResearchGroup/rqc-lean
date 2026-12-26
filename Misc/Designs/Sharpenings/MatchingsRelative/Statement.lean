import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement

/-!
# Random perfect matchings, `k = 2`, relative error: the sharp depth (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`). It improves the depth of
`RelativeDesignMatchings` (`Designs/Weak/Relative/SecondMoments/ArchitecturesStatement.lean`), which is
`20 log (16 q n²/ε)`, to its true leading term as `n` grows, if `log (1/ε) = o(n)`.

## Main statement

* `RelativeDesignMatchingsSharp`: `log (n/ε) / log ((q² + 1)/2)` layers plus two explicit terms, which are of lower
  order if `log (1/ε) = o(n)`. For qubits the first term is `1.09 log (n/ε)`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real
open ApproxDesign (IsRelativeDesign scheduleLaw)

/-- **Random perfect matchings.** Let `n` be even and `40000 q² log (n/ε) ≤ n`, that is, `n` is large and
`log (1/ε)` is at most a small constant times `n`. Then `T` independent uniformly random perfect matchings, with
independent Haar gates on the pairs, form a weak 2-design with relative error `ε ≤ 1` as soon as
`T ≥ log (n/ε) / log ((q² + 1)/2) + 36 log (8000 q² log (n/ε)) + 2000 q² log (n/ε)² / n`.

The last term is at most `1` if `2000 q² log (n/ε)² ≤ n`, in particular for fixed `q` and `ε` and large `n`. The second
term is of lower order but not small: for qubits it exceeds the first one until `log (n/ε)` is about `550`. The first
term is the true one: by `RelativeDepthLowerMatchings` (`Results/LowerBounds/WeakRelativeError.lean`) such a design
needs at least `(log (n/ε) - log (3 (q + 1)/(q - 1))) / log ((q² + 1)/2)` layers if `ρ^n ≤ ε ≤ 1`, where
`ρ² = 1 - ((q - 1)/(q + 1))⁴`. -/
def RelativeDesignMatchingsSharp : Prop :=
  ∀ (n q T : ℕ) [NeZero q] (ε : ℝ), 2 ≤ q → 2 ≤ n → Even n → 0 < ε → ε ≤ 1 →
    40000 * (q : ℝ) ^ 2 * log (n / ε) ≤ n →
    log (n / ε) / log (((q : ℝ) ^ 2 + 1) / 2) + 36 * log (8000 * (q : ℝ) ^ 2 * log (n / ε)) +
        2000 * (q : ℝ) ^ 2 * log (n / ε) ^ 2 / n ≤ T →
    IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

end StrongDesign

end
