import Mathlib.Analysis.SpecialFunctions.Log.Base
import Results.Weak.Relative.HigherMoments

/-!
# Weak relative-error `k`-designs on every architecture, with an explicit constant: statement

`RelKDesignExplicit` is `RelKDesign` (`Results/Weak/Relative/HigherMoments.lean`) with the explicit number
`200000 log₂ q` in place of a constant whose existence is asserted. The notions are those of that file.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs on every architecture, explicit constant.** Every fixed schedule on `n ≥ 2` sites
of dimension `q ≥ 2` that contains `K ≥ 200000 log₂(q) (k L log(1 + n/L) + log(1/ε))` disjoint windows, where
`L = log(2k)`, is a weak `k`-design with relative error `ε ≤ 1`, for every `k ≥ 1`. A window is a block of consecutive
gates that connects all `n` sites; the gates between the windows are arbitrary. -/
def RelKDesignExplicit : Prop :=
  ∀ (q k n L K : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S K IsWindow →
    200000 * Real.logb 2 q * relCount k n ε ≤ K → IsRelativeDesign (circuitLaw q S) k ε

end StrongKDesign

end
