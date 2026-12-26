import Designs.Constants.AnyGraphStatement
import Designs.Model.MiddleStatement

/-!
# The middle conclusion for a class of windows: definition

This file imports only Mathlib (through the Statement files `Results/ConstantsInternal.lean` and
`MiddleStatement.lean`) and is part of the audit surface.

## Definitions

* `MiddleWinAt`: the middle conclusion for a window class at one `θ` (the inner body of `MiddleGSweep`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The middle conclusion for a window class `Pw` at one `θ` (the body of `MiddleGSweep` with `IsGSweep g`
replaced by `Pw` and `N θ`, `η θ` by numbers). -/
def MiddleWinAt (n q k : ℕ) (Pw : List (Edge n) → Prop) (θ : ℝ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ (a b : ℕ) (W : Fin a → Edge n) (T : Fin b → Edge n), MErrLe (q := q) W η → HasWindows T N Pw →
    AFwdLe (lawAvg (q := q) (cat W T)) k θ ∧ AFwdLe (lawInvAvg (q := q) (cat T W)) k θ

end StrongKDesign

end
