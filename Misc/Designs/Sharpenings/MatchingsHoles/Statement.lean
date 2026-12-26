import Designs.Model.MatchingStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Random perfect matchings, two queries: the sharp coefficient of `log n`

Let `u = 2/(q² + 1)` and `m = 2 - u`, the mean factor by which one layer enlarges a small support, and let
`n ≥ (20 q)⁴` be even. Random perfect matching layers form a strong `ε`-approximate 2-design for every `ε ≤ 1` if
`T ≥ ((1 + log m / (2 log (1/u))) log n + log (1/ε) + log (375 q³)) / (log m - 33/n)`.

The term `33/n` changes the depth by `O(1)` as long as `log (1/ε) = O(n)`. Up to that term the bound is
`log n / log m + log n / (2 log (1/u)) + log (1/ε) / log m + O_q(1)`. The coefficient of `log n` is the one in the lower
bound `TwoDesignPerfectMatchingsLower` (`Results/LowerBounds/TwoDesignsSharp`); the coefficient of `log (1/ε)` is not
matched by a lower bound here. The first part is the time in which a
single site grows to a constant fraction of the system, the second the time in which `√n` differences to the
stationary support disappear.

For qubits this is `2.67 log n + 2.13 log (1/ε) + 17.1` layers. `TwoDesignPerfectMatchings`
(`Results/Strong/Additive/SecondMoments`) has `6.64 log n + 3.32 log (2/ε)`, for `n ≥ 10`. As `q` grows the coefficient
of `log n` tends to `1 / log 2 = 1.44`, instead of `2 / log 2 = 2.89`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open Real
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Random perfect matchings on many sites.** Here `m = 2 - 2/(q² + 1)` and `1/u = (q² + 1)/2`. -/
def TwoDesignPerfectMatchingsLarge : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → Even n → (20 * q) ^ 4 ≤ n → 0 < ε → ε ≤ 1 →
    ((1 + log (2 - 2 / ((q : ℝ) ^ 2 + 1)) / (2 * log (((q : ℝ) ^ 2 + 1) / 2))) * log n + log (1 / ε) +
        log (375 * (q : ℝ) ^ 3)) / (log (2 - 2 / ((q : ℝ) ^ 2 + 1)) - 33 / n) ≤ T →
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

end StrongDesign

end
