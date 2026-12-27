import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Architectures
import Misc.Designs.Sharpenings.SlowestGraph.Fill

/-!
# Strong 2-designs on every connected graph

* `strongAddLowDegree`: the theorem `StrongAddLowDegree`, from `notAbs_le_exp` and the influence and connectivity criteria.
* `isStrongDesign_of_cube_le`: `(1 + δ) (2/27) n³ / wallSpeed q` gates suffice on every connected graph.
-/

open Finset

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW)
open ApproxDesign (IsStrongDesign randomEdgeLaw)

theorem strongAddLowDegree : StrongAddLowDegree := by
  sorry

theorem isStrongDesign_of_cube_le {q : ℕ} (hq : 2 ≤ q) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ T : ℕ,
      (1 + δ) * (2 / 27) * (n : ℝ) ^ 3 / wallSpeed q ≤ T → IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε := by
  sorry

end StrongDesign.SlowestGraph

end
