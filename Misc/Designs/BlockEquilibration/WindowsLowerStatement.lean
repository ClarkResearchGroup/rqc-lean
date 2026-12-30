import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.Laws

/-!
# The number of connected windows for a weak 2-design cannot be lowered: statements

Audit surface for the lower bounds that belong to `StrongDesign.RelativeDesignSharpWindows`
(`Designs/Weak/Relative/SecondMoments/SharpWindows/Statement.lean`). The proofs are in
`Misc/Designs/BlockEquilibration/Quantum/WindowsLower.lean`. This file imports only Mathlib (through the Statement files
and definitions it imports).

## Main statements

* `RelativeDesignWindowsLower`: for even `n ≥ 4` and `exp (-n²) ≤ ε` there are schedules with
  `log (n/ε) / log ((q² + 1)/(2q)) - 220` disjoint windows that are not weak 2-designs with relative error `ε`.
* `RelativeDesignWindowsLowerAll`: the same for every `ε > 0`, with the `n`-dependent rate
  `log ((q² + 1)/(2q cos(π/n)))`.
-/

noncomputable section

namespace StrongDesign

open Real
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **The coefficient `1/log ((q² + 1)/(2q))` in `RelativeDesignSharpWindows` cannot be lowered.** For every even `n ≥ 4`,
every `q ≥ 2` and every `ε ≥ exp (-n²)`, and for every number of windows `R ≤ log (n/ε) / log ((q² + 1)/(2q)) - 220`,
there is a schedule with `R` disjoint windows that is not a weak 2-design with relative error `ε`. The schedule is made of
the two brickwork layers `A` and `B`, in the order `AB|BA|AB|...`.

The lower bound on `ε` cannot be dropped: for fixed `n` and `ε → 0`, every schedule needs only
`log (1/ε) / log ((q² + 1)/(2q cos(π/n)))` windows, up to a constant that depends on `n` and `q`
(`TwoCopyWindowProductGap` in `Results/SpectralGap.lean`). -/
def RelativeDesignWindowsLower : Prop :=
  ∀ (n q R : ℕ) (ε : ℝ), Even n → 4 ≤ n → 2 ≤ q → exp (-(n : ℝ) ^ 2) ≤ ε →
    (R : ℝ) ≤ log (n / ε) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) - 220 →
    ∃ (L : ℕ) (S : Fin L → Edge n), HasWindows S R IsWindow ∧ ¬ IsRelativeDesign (circuitLaw q S) 2 ε

/-- **The same schedules for every `ε > 0`.** `R` windows are not always enough if
`R + 1 < log (n/(10 ε)) / log ((q² + 1)/(2q cos(π/n)))`. -/
def RelativeDesignWindowsLowerAll : Prop :=
  ∀ (n q R : ℕ) (ε : ℝ), Even n → 4 ≤ n → 2 ≤ q → 0 < ε →
    (R : ℝ) + 1 < log (n / (10 * ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q * cos (π / n))) →
    ∃ (L : ℕ) (S : Fin L → Edge n), HasWindows S R IsWindow ∧ ¬ IsRelativeDesign (circuitLaw q S) 2 ε

end StrongDesign
