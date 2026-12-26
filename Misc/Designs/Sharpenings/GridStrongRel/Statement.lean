import Designs.Graphs.GridDStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws

/-!
# Brickwork on a `D`-dimensional grid, strong relative error of order two: statement

This file imports only Mathlib (through the Statement files it imports).

`GridStrongRel`: brickwork on the open grid of side `L` in `D` dimensions, `n = L ^ D` sites, is a strong 2-design with
relative error `ε` in depth `(2 n log q + log (1/ε)) / log ((q² + 1)/(2 q))`, up to terms of lower order in `n`. The
leading term does not depend on `D` or on the order of the layers. For qubits it is `6.22 n`. For large `q` it tends to
`2 n`, the value of the known lower bound `2 n log q / log (q + 1/q)`, so it is sharp in this limit.

`GridBrickworkRelDesign` (`Results/Strong/Relative.lean`) is the theorem for every `k`, with a much larger constant.
-/

noncomputable section

namespace StrongKDesign

open Real
open StrongDesign (brickwork IsBrickOrder)
open ApproxDesign (IsStrongRelativeDesign circuitLaw)

/-- **Strong relative-error 2-designs from brickwork on a `D`-dimensional grid, with a small constant.** `T` layers of
brickwork on the grid of side `L ≥ 3 D + 1` with independent Haar gates on `U(q²)`, `q ≥ 2`, form a strong 2-design with
relative error `ε ≤ 1` if `T ≥ 3 D + ((2 L^D + 4 L^(D−1)) log q + log (1/ε)) / log ((q² + 1)/(2 q))`. The order `σ` of the
layers is any periodic order that contains each of the `2 D` layers once in a period. -/
def GridStrongRel : Prop :=
  ∀ (q D L T : ℕ) (σ : ℕ → Fin D × Fin 2) (ε : ℝ), 2 ≤ q → 1 ≤ D → 3 * D + 1 ≤ L → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ →
    3 * D + ((2 * (L : ℝ) ^ D + 4 * (L : ℝ) ^ (D - 1)) * log q + log (1 / ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
      IsStrongRelativeDesign (circuitLaw q (brickwork L D T σ).get) 2 ε

end StrongKDesign

end
