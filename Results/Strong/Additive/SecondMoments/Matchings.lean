import Designs.Model.MatchingStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Strong 2-designs from random matchings

* `TwoDesignMatchings`: `136 log (2n/ε)` layers. Each layer is a uniformly random maximum matching of the `n` sites,
  with an independent Haar random gate on each pair.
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

end StrongDesign

end
