import Designs.Model.MatchingStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Random perfect matchings, two queries: the depth for large `n`

Let `m = 2 - 2/(q² + 1)`, the mean factor by which one layer enlarges a small support, and let `n ≥ (20 q)⁴` be even.
Random perfect matching layers form a strong `ε`-approximate 2-design for every `ε ≤ 1` if
`T ≥ (3/2 log n + log (1/ε) + log (42 q)) / (log m - 128/n)`.

For qubits this is `3.19 ln n + 2.13 ln (1/ε) + 9.5` layers; the term `128/n` changes the depth by `O(1)` as long as
`ln (1/ε) = O(n)`. `TwoDesignPerfectMatchings` (`Results/Strong/Additive/SecondMoments`) has
`6.64 ln n + 3.32 ln (2/ε)`, for `n ≥ 10`. For large `q` the coefficient of `ln n` is `3/(2 ln 2) = 2.16` instead of
`2/ln 2 = 2.89`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open Real
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Random perfect matchings on many sites.** -/
def TwoDesignPerfectMatchingsLarge : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → Even n → (20 * q) ^ 4 ≤ n → 0 < ε → ε ≤ 1 →
    (3 / 2 * log n + log (1 / ε) + log (42 * q)) / (log (2 - 2 / ((q : ℝ) ^ 2 + 1)) - 128 / n) ≤ T →
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

end StrongDesign

end
