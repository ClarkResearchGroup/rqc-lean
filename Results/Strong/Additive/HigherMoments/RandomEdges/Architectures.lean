import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random edges: specific graphs

* `RandomEdgeAllToAllConstCasc`: every gate on a uniformly random pair of sites,
  `3 · 10⁷ (1 + log q)² · n k log(2k) log(2nk/ε)` gates.
* `RandomEdgeStarConstCasc`: random edges of a star, `1.2 · 10¹⁰ (1 + log q)² · n k log(2k) log(2nk/ε)` gates.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **All-to-all random circuits.** For `q ≥ 2`, `k ≥ 2`, `n ≥ 2` and `ε ≤ 1`,
`T ≥ 3 · 10⁷ (1 + log q)² n k log(2k) log(2nk/ε)` gates on uniformly random pairs of sites form a strong `ε`-approximate
`k`-design. -/
def RandomEdgeAllToAllConstCasc : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    3 * 10 ^ 7 * (1 + Real.log q) ^ 2 * n * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T →
      IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Random edges of a star**: `T ≥ 1.2 · 10¹⁰ (1 + log q)² · n k log(2k) log(2nk/ε)` gates form a strong
`ε`-approximate `k`-design. -/
def RandomEdgeStarConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      2 * randomEdgePolyC q * (n * rowA k n ε) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW (starGraph c)) T) k ε

end StrongKDesign

end
