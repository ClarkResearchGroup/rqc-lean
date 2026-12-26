import Designs.Graphs.GridDStatement
import Results.Definitions.Laws

/-!
# Brickwork on a `D`-dimensional grid, weak relative error of order two: statement

This file imports only Mathlib (through the Statement files it imports).

`GridWeakRelSharp`: brickwork on the open grid of side `L` in `D ≥ 2` dimensions, `n = L ^ D` sites, is a weak 2-design
with relative error `ε` in depth `log n / (2 log ((q² + 1)/(2 q)))`, up to terms of order `log (1/ε)` and `log log (n/ε)`.
The coefficient of `log n` does not depend on `D`. The other constants are far from optimal.

The order of the layers is periodic with period `2 D` (`IsBrickOrder`), and the two layers of one direction follow each
other. The standard order `(1, even), (1, odd), (2, even), …` is of this form.
-/

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (brickwork IsBrickOrder)
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error 2-designs from brickwork on a `D`-dimensional grid, with the sharp coefficient of `log n`.**
`T` layers of brickwork on the grid of side `L` in `D ≥ 2` dimensions with independent Haar gates on `U(q²)`, `q ≥ 2`,
form a weak 2-design with relative error `ε ≤ 1` if
`T ≥ log (L^D) / (2 log ((q² + 1)/(2 q))) + 10 D log (1/ε) + 10⁸ 9^D (log q)² (1 + log (1 + log (L^D/ε)))`
and `L ≥ 10⁶ 9^D (1 + log (L^D/ε))³`. -/
def GridWeakRelSharp : Prop :=
  ∀ (q D L T : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 2 ≤ q → 2 ≤ D → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    10 ^ 6 * 9 ^ D * (1 + log ((L : ℝ) ^ D / ε)) ^ 3 ≤ L →
    log ((L : ℝ) ^ D) / (2 * log (((q : ℝ) ^ 2 + 1) / (2 * q))) + 10 * D * log (1 / ε) +
        10 ^ 8 * 9 ^ D * log q ^ 2 * (1 + log (1 + log ((L : ℝ) ^ D / ε))) ≤ T →
      IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε

end StrongKDesign

end
