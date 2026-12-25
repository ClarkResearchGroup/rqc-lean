import Designs.Model.MatchingStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Strong 2-designs from random matchings

* `TwoDesignMatchings`: `136 log (2n/ε)` layers. Each layer is a uniformly random maximum matching of the `n` sites,
  with an independent Haar random gate on each pair.
* `TwoDesignPerfectMatchings`: for even `n ≥ 10`, `(2 log n + log (2/ε)) / log (1/ρ)` layers with
  `ρ = matchingRate q = 1/2 + 2u/3 - u²/6`, `u = 2/(q² + 1)`. For qubits `ρ = 0.74`, and `ρ → 1/2` as `q → ∞`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open Real
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Random matchings.** `R ≥ 136 log (2n/ε)` layers form a strong `ε`-approximate 2-design. Each layer is an
independent, uniformly random maximum matching of the `n` sites, with an independent Haar random gate on each pair. -/
def TwoDesignMatchings : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (R : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    136 * log (2 * n / ε) ≤ R →
    IsStrongDesign (scheduleLaw q (matchingSchedule n R)) 2 ε

/-- `ρ = 1/2 + 2u/3 - u²/6` with `u = 2/(q² + 1)`: the factor by which one layer of a random perfect matching reduces
the error of a two-query experiment. -/
def matchingRate (q : ℕ) : ℝ :=
  1 / 2 + 2 * (2 / ((q : ℝ) ^ 2 + 1)) / 3 - (2 / ((q : ℝ) ^ 2 + 1)) ^ 2 / 6

/-- **Random perfect matchings**, `n ≥ 10` even. `T ≥ (2 log n + log (2/ε)) / log (1/ρ)` layers with
`ρ = matchingRate q` form a strong `ε`-approximate 2-design. For qubits this is `6.64 log n + 3.32 log (1/ε) + 2.31`. -/
def TwoDesignPerfectMatchings : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → Even n → 10 ≤ n → 0 < ε → ε ≤ 1 →
    (2 * log n + log (2 / ε)) / log (1 / matchingRate q) ≤ T →
    IsStrongDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

end StrongDesign

end
