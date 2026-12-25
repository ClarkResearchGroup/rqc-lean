import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.ScheduleLawStatement
import Designs.ApproxDesign.VariantStatement
import Designs.LowerBounds.RelativeMixed.Statement
import Designs.Strong.Relative.BrickworkStatement
import Designs.Strong.Relative.MatchingStatement

/-!
# The order of the strong relative-error depth of random matchings and of brickwork: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Proof.lean`.

Strong relative error is `ApproxDesign.IsStrongRelativeDesign`. In a circuit of `T` layers of disjoint gates every site
carries at most `T` gates. Strong relative error `ε` at order `k ≥ 2` needs at least
`mixedGateBound n q (1 + ε) = ((n − 1) log q² − log (1 + ε)) / log (q² + 1)` gates per site (`MixedRandomBound`), so it
needs at least this many layers. For `ε ≤ 1` and `n ≥ 4` this number is at least `n / 2`.

## Main statements

* `MatchingRelOrder`: the lower bound together with the upper bound of `MatchingRelDesign`, for random matchings.
* `BrickworkRelOrder`: the lower bound together with the upper bound of `BrickworkRelDesign`, for one-dimensional
  brickwork.

For fixed `q`, `k` and `ε` both bounds are linear in `n`, and the lower one does not depend on `k ≥ 2`. The depth
therefore has the same order in `n` for every constant `k ≥ 2`.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongRelativeDesign circuitLaw scheduleLaw)

/-- **Linear depth from both sides, random matchings.** For `k ≥ 2` and `ε > 0`, `T` independent random matching layers
form a strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always
if `T ≥ (2 n k log q + log (1/ε)) / matchRate q`. -/
def MatchingRelOrder : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε →
    (∀ T : ℕ, IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε → mixedGateBound n q (1 + ε) ≤ T) ∧
      ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) / matchRate q ≤ T →
        IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

/-- **Linear depth from both sides, one-dimensional brickwork.** For `k ≥ 2` and `ε > 0`, `T` layers of brickwork form a
strong `k`-design with relative error `ε` only if `T ≥ ((n − 1) log q² − log (1 + ε)) / log (q² + 1)`, and always if
`T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q`. -/
def BrickworkRelOrder : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε →
    (∀ T : ℕ, IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε → mixedGateBound n q (1 + ε) ≤ T) ∧
      ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T →
        IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

end StrongKDesign

end
