import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random edges: specific graphs

* `RandomEdgeAllToAllConstCasc`: every gate on a uniformly random pair of sites, `C(q) · n k log(2k) log(2nk/ε)`
  gates.
* `RandomEdgeStarConstCasc`: random edges of a star, `350 middleC q k · n log (n/ε)` gates.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **All-to-all random circuits.** For every `q ≥ 2` there is `C > 0` such that, for `k ≥ 2`, `n ≥ 2` and `ε ≤ 1`,
`T ≥ C n k log(2k) log(2nk/ε)` gates on uniformly random pairs of sites form a strong `ε`-approximate `k`-design. -/
def RandomEdgeAllToAllConstCasc : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, C * n * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T →
        IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Random edges of a star**: `T ≥ 350 · middleC q k · n log (n/ε)` gates form a strong `ε`-approximate
`k`-design. -/
def RandomEdgeStarConstCasc : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k →
    ∀ (n : ℕ) (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      350 * middleC q k * (n * Real.log (n / ε)) ≤ T →
      IsStrongDesign (randomEdgeLaw q (reW (starGraph c)) T) k ε

end StrongKDesign

end
