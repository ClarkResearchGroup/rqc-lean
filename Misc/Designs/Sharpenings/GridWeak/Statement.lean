import Designs.Graphs.GridDStatement
import Results.Definitions.Laws

/-!
# Brickwork on a `D`-dimensional grid, weak relative error of order two: statement

This file imports only Mathlib (through the Statement files it imports).

`GridWeakRel`: brickwork on the open grid of side `L` in `D ≥ 2` dimensions, `n = L ^ D` sites, is a weak 2-design
with relative error `ε` in depth `log n / (2 log ((q² + 1)/(2 q)))`, up to terms of order `log (1/ε)` and
`log log (n/ε)`.
The coefficient of `log n` is half the one-dimensional one and does not depend on `D`. It is not claimed to be optimal:
the known lower bound has coefficient `1/log ((q² + 1)/2)`. The other constants are far from optimal.

The order of the layers is periodic with period `2 D` (`IsBrickOrder`), and the two layers of one direction follow each
other. The standard order `(1, even), (1, odd), (2, even), …` is of this form.
-/

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (brickwork IsBrickOrder)
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error 2-designs from brickwork on a `D`-dimensional grid, with half the
one-dimensional coefficient of `log n`.**
`T` layers of brickwork on the grid of side `L` in `D ≥ 2` dimensions with independent Haar gates on `U(q²)`, `q ≥ 2`,
form a weak 2-design with relative error `ε ≤ 1` if the two layers of each direction follow each other in the order `σ`,
`T ≥ log (L^D) / (2 log ((q² + 1)/(2 q))) + 10 D log (1/ε) + 500 D³ (1 + log (1 + log (L^D/ε)))`
and `L ≥ 1000 D (1 + log (L^D/ε))²`. The last term is of lower order, but larger than the first unless `n` is
astronomically large. -/
def GridWeakRel : Prop :=
  ∀ (q D L T : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 2 ≤ q → 2 ≤ D → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → (∀ s, (σ (2 * s + 1)).1 = (σ (2 * s)).1) →
    1000 * D * (1 + log ((L : ℝ) ^ D / ε)) ^ 2 ≤ L →
    log ((L : ℝ) ^ D) / (2 * log (((q : ℝ) ^ 2 + 1) / (2 * q))) + 10 * D * log (1 / ε) +
        500 * D ^ 3 * (1 + log (1 + log ((L : ℝ) ^ D / ε))) ≤ T →
      IsRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε

end StrongKDesign

end
