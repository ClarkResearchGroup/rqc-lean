import Designs.Strong.Additive.SecondMoments.Sweeps.Grid.Isoperimetry
import Designs.Weak.Relative.HigherMoments.Criteria.Boundary
import Designs.Weak.Relative.HigherMoments.RandomEdges.Boundary

/-!
# Random pairs and grids: the boundaries of small sets

The proofs of `RelRandomPairsLinear`, `RelGridRandomEdge` and `RelGridBrickwork`
(`Results/Weak/Relative/HigherMomentsBoundary.lean`) from the general theorems `relRandomEdgeBoundary` and
`relWindowsBoundary`.

## Main results

* `cutCap_le_unifW`: a uniformly random pair crosses `A` with probability at least `min(|A|, |Aᶜ|) / n`.
* `cutCap_le_grid`: on the grid in `D` dimensions at least `c (log 2k)^(-1/D) · cutCap k A` edges lead out of `A`.
* **`relRandomPairsLinear`**, **`relGridRandomEdge`**, **`relGridBrickwork`**.
-/

noncomputable section

namespace StrongKDesign

/-- **Uniformly random pairs of sites**: the proof of `RelRandomPairsLinear`. -/
theorem relRandomPairsLinear : RelRandomPairsLinear := by
  sorry

/-- **Random edges of a grid**: the proof of `RelGridRandomEdge`. -/
theorem relGridRandomEdge : RelGridRandomEdge := by
  sorry

/-- **Brickwork on a grid**: the proof of `RelGridBrickwork`. -/
theorem relGridBrickwork : RelGridBrickwork := by
  sorry

end StrongKDesign

end
