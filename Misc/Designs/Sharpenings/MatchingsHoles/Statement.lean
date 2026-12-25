import Designs.Model.MatchingStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Random perfect matchings, two queries: the depth for large `n`

Let `m = 2 - 2/(q² + 1)`, the mean factor by which one layer enlarges a small support, and let `n ≥ (100 q)⁴` be even.
Random perfect matching layers form a strong `ε`-approximate 2-design

* `TwoDesignPerfectMatchingsLarge`: for `ε ≥ 1/√n`, if `T ≥ (3/2 log n + log (1/ε) + log (100 q)) / log m`;
* `TwoDesignPerfectMatchingsLargeEps`: for every `ε ≤ 1`, if
  `T ≥ (3/2 log n + log (100 q)) / log m + log (1/ε) / log (1/ρ)`, `ρ = 11/20 + 3/(4 (q² + 1))`.

For qubits the first is `3.19 ln n + 2.13 ln (1/ε) + 11.3` layers, and `log (1/ε)` has the factor `2.80` in the second.
`TwoDesignPerfectMatchings` (`Results/Strong/Additive/SecondMoments`) has `6.64 ln n + 3.32 ln (2/ε)`, for `n ≥ 10`. For
large `q` the coefficient of `ln n` is `3/(2 ln 2) = 2.16` instead of `2/ln 2 = 2.89`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open Real
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Random perfect matchings on many sites.** -/
def TwoDesignPerfectMatchingsLarge : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → Even n → (100 * q) ^ 4 ≤ n → 1 / √n ≤ ε → ε ≤ 1 →
    (3 / 2 * log n + log (1 / ε) + log (100 * q)) / log (2 - 2 / ((q : ℝ) ^ 2 + 1)) ≤ T →
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

/-- Random perfect matchings on many sites, with an arbitrarily small error. -/
def TwoDesignPerfectMatchingsLargeEps : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → Even n → (100 * q) ^ 4 ≤ n → 0 < ε → ε ≤ 1 →
    (3 / 2 * log n + log (100 * q)) / log (2 - 2 / ((q : ℝ) ^ 2 + 1)) +
      log (1 / ε) / log (1 / (11 / 20 + 3 / (4 * ((q : ℝ) ^ 2 + 1)))) ≤ T →
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

end StrongDesign

end
