import Misc.Designs.Sharpenings.SlowestGraph.Lower
import Misc.Designs.Sharpenings.SlowestGraph.Upper

/-!
# The slowest graph for strong additive 2-designs

* `strongAddLowDegree : StrongAddLowDegree` (in `Upper.lean`).
* `slowestGraph : SlowestGraph`.
-/

namespace StrongDesign.SlowestGraph

theorem slowestGraph : SlowestGraph := by
  intro q ε δ hq hε hδ
  obtain ⟨n₁, h₁⟩ := isStrongDesign_of_cube_le hq hε hδ
  obtain ⟨n₂, h₂⟩ := not_isStrongDesign_lollipop hq hε hδ
  refine ⟨max (max n₁ n₂) 1, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · exact h₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
  · exact lollipop_connected ((le_max_right _ _).trans hn)
  · exact h₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)

end StrongDesign.SlowestGraph
