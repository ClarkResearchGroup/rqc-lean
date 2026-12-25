import Designs.Constants.AnyGraphStatement
import Designs.Model.MiddleStatement

/-!
# Explicit constants of the middle theorem for arbitrary `g`-sweeps, pinched levels: definitions

This file imports only Mathlib (through the Statement files `Results/ConstantsInternal.lean` and
`MiddleStatement.lean`) and is part of the audit surface. It belongs to the count `NarbP` of the middle theorem for
arbitrary `g`-sweep schedules in which each pair-removal level starts from the value `log 2 + t/4` instead of
`2 k n log q`, so that a level costs `⌈(1 + a) log (2 / tmin)⌉₊` windows (no `log n`), and, when the cells
fit, the level rate `a = min lvlAc arbA0R` is at most the rate `lvlAc` of a pinching over `lvlS` disjoint cells of
`lvlM` sites each, which does not depend on `n` or `θ`.

## Definitions

* `MiddleWinAt`: the middle conclusion for a window class at one `θ` (the inner body of `MiddleGSweep`).

The levels are covered in three regimes of `n`: if `n < 2 arbEll`, all sectors are within `tmin/2` after `arbNordR`
windows; if `2 arbEll ≤ n` and `lvlS · lvlM ≤ n`, the levels use the cell pinching (or the region twirl when its
rate is smaller); otherwise the levels use the region twirl over the first `2 arbEll` positions of a window.
`NarbP` is at most the count `NarbR` without pinching (`NarbP_le_NarbR`,
`Misc/Designs/StrongKDesign/MiddleArbPinchConst.lean`).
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
