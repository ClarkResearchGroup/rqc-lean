import Designs.Model.MatchingStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Strong `k`-designs from random matchings

* `MatchingDesign`: `C k log(2k) log(2nk/ε)` layers, where `C` depends on `q` only. Each layer is a uniformly random
  maximum matching of the `n` sites, with an independent Haar random gate on each pair.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Strong `k`-designs from independent random matchings.** `T ≥ C k log(2k) log(2nk/ε)` layers suffice, where `C`
depends on `q` only. -/
def MatchingDesign : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T →
        IsStrongDesign (scheduleLaw q (matchingSchedule n T)) k ε

end StrongKDesign

end
