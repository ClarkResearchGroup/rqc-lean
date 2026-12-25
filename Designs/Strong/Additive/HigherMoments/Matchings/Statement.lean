import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.ScheduleLawStatement
import Designs.Model.ErrorStatement
import Designs.Model.MatchingStatement

/-!
# Strong `k`-designs from independent random matchings: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`scheduleLaw q (matchingSchedule n T)` is the law of the circuit on `n` sites of local dimension `q` made of `T` layers,
each a uniformly random maximum matching of the complete graph with independent Haar gates on `U(q²)`
(`Designs/Model/MatchingStatement.lean`). `ApproxDesign.IsStrongDesign ν k ε` (`Designs/ApproxDesign/Statement.lean`)
says that with `k` adaptive queries to any of `U, Uᵀ, U†, Ū` the circuit is told apart from a Haar random unitary with
probability at most `1/2 + ε/2`.

## Statements

* `MatchingDesign`: for all `q ≥ 2` there is `C` such that for all `k ≥ 2`, `n ≥ 2`, `0 < ε ≤ 1`, every `T ≥ C k log(2k) log(2nk/ε)` layers give a strong `k`-design with error `ε`. The constant
  does not depend on `k`, `n` or `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- **Strong `k`-designs from independent random matchings** in depth `O(k log(2k) log(nk/ε))`. -/
def MatchingDesign : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T →
        IsStrongDesign (scheduleLaw q (matchingSchedule n T)) k ε

end StrongKDesign

end
