import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random edges: specific graphs

* `RandomEdgeAllToAllConstCasc`: every gate on a uniformly random pair of sites,
  `2 · 10¹² (1 + log q)³ · n k log(2k) log(2nk/ε)` gates.
* `RandomEdgeStarConstCasc`: random edges of a star, `2 · 10¹² (1 + log q)³ · n k log(2k) log(2nk/ε)` gates.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **All-to-all random circuits**: `T ≥ 2 · 10¹² (1 + log q)³ · n k log(2k) log(2nk/ε)` gates on uniformly random pairs of
sites form a strong `ε`-approximate `k`-design. -/
def RandomEdgeAllToAllConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      2 * randomEdgePolyC q * (n * rowA k n ε) ≤ T →
      IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Random edges of a star**: `T ≥ 2 · 10¹² (1 + log q)³ · n k log(2k) log(2nk/ε)` gates form a strong
`ε`-approximate `k`-design. -/
def RandomEdgeStarConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      2 * randomEdgePolyC q * (n * rowA k n ε) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW (starGraph c)) T) k ε

end StrongKDesign

end
