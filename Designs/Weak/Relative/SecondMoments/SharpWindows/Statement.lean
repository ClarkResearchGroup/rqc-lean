import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.Laws

/-!
# The sharp number of connected windows for a weak 2-design: statement

This file imports only Mathlib (through the Statement files and definitions it imports) and is an audit surface; the
proof is in `Design.lean`. A window is a block of consecutive gates whose graph connects all sites.

## Main statement

* `RelativeDesignSharpWindows`: every fixed schedule with
  `(log (n/ε) + log (1 + log n)) / log ((q² + 1)/(2q)) + 110` disjoint windows is a weak 2-design with relative
  error `ε`.
-/

noncomputable section

namespace StrongDesign

open Real
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Connected windows, on every architecture, with the sharp coefficient of `log n`.** A fixed schedule that contains
`R ≥ (log (n/ε) + log (1 + log n)) / log ((q² + 1)/(2q)) + 110` disjoint blocks of consecutive gates, each of which
connects all sites, is a weak 2-design with relative error `ε`. The gates between the blocks are arbitrary. For qubits
the coefficient of `log (n/ε)` is `1/log (5/4) ≈ 4.48`.

The coefficient cannot be lowered: for even `n ≥ 4` and `ε ≥ exp (-n²)` there are schedules with
`log (n/ε) / log ((q² + 1)/(2q)) - 220` windows that are not weak 2-designs with relative error `ε`
(`RelativeDesignWindowsLower` in `Misc/Designs/BlockEquilibration/WindowsLowerStatement.lean`). They are made of the
brickwork layers `A`, `B` in the order `AB|BA|AB|...`: this has one window per block but only one new layer per block,
because a repeated layer changes nothing. Brickwork cut as `AB|AB|...` has two new layers per window and needs only half
as many windows.

`RelativeDesignFixedSchedule` (`Results/Weak/Relative/SecondMoments.lean`) has the larger coefficient
`1/log ((q+1)²/(4q))` and no additive constant. For qubits and `ε ≥ 0.01` it needs fewer windows as long as `n/ε` is below
about `10^13`. -/
def RelativeDesignSharpWindows : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    (log (n / ε) + log (1 + log n)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 110 ≤ R →
    IsRelativeDesign (circuitLaw q S) 2 ε

end StrongDesign
