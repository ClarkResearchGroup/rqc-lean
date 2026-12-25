import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.ScheduleLawStatement
import Designs.Strong.Additive.HigherMoments.Matchings.Statement

/-!
# Strong `k`-designs from independent random matchings, constant depending on `k`: statement

This file imports only Mathlib (through the Statement files it imports).
The proof is in
`Misc/Designs/Architectures/Matchings/Complete/MatchingDesign.lean`.

* `MatchingDesignGap`: `MatchingDesign` with a constant `C` that may depend on `k`.

Superseded: it follows from `MatchingDesign` (`Designs/Strong/Additive/HigherMoments/Matchings/Statement.lean`),
where the constant does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **The same with a constant that may depend on `k`.** -/
def MatchingDesignGap : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T →
        IsStrongDesign (scheduleLaw q (matchingSchedule n T)) k ε

end StrongKDesign

end
