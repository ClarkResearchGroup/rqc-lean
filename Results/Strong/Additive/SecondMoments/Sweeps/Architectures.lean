import Designs.Graphs.GridDStatement
import Designs.Model.TwoQueries.Statement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong 2-designs from sweeps: brickwork

* `TwoDesignBrickwork`: brickwork on the `D`-dimensional grid of side `L`, for every order of the `2 D` layers. The
  depth is of order `L + log (n/ε)` for fixed `D`. One-dimensional brickwork is `D = 1`.
-/

noncomputable section

namespace StrongDesign

open Real
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Brickwork on the `D`-dimensional grid of side `L`.** The `2 D` types of layers (one direction, even or odd
bonds) follow each other in any order that repeats with period `2 D`. Every depth
`T ≥ 2 D (34 D² L + 26 log (2n/ε) + 1)`, with `n = L^D` sites, gives a strong `ε`-approximate 2-design. -/
def TwoDesignBrickwork : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    2 * D * (34 * (D : ℝ) ^ 2 * L + 26 * log (2 * (L : ℝ) ^ D / ε) + 1) ≤ T →
    IsStrongDesign (circuitLaw q S) 2 ε

end StrongDesign

end
