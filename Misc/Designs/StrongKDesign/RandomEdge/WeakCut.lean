import Misc.Designs.StrongKDesign.RandomEdge.Assembly
import StrongKDesign.RandomEdge.TreePacking

/-!
# Weak k-designs from i.i.d. random edges: the min-cut headline

Main result: `weakRandomEdgeCutGap : WeakRandomEdgeCutGap` (stated in
`Misc/Designs/StrongKDesign/WeakRandomEdgeStatement.lean`).
If every nonempty proper set of sites has cut weight at least `c > 0` under the edge law `w`, then
`T ≥ randEdgeC q k Δ / c · log(n k log q / ε²)` i.i.d. random two-site Haar gates (with `Δ = pathGap q k > 0`)
form a weak `ε`-approximate `k`-design. It combines `weakRandomEdgeCutGap_of_packing` (`Misc/Designs/StrongKDesign/RandomEdge/Assembly.lean`)
with the fractional tree packing `treePackingE_of_cutBound` (`RandomEdge/TreePacking.lean`).
-/

namespace StrongKDesign

/-- The min-cut headline: a cut bound `c` on the edge law gives a weak `k`-design after
`randEdgeC q k (pathGap q k) / c · log(n k log q / ε²)` i.i.d. random gates. -/
theorem weakRandomEdgeCutGap : WeakRandomEdgeCutGap :=
  weakRandomEdgeCutGap_of_packing fun _ _ _ hn hc hw => treePackingE_of_cutBound hn hc hw

end StrongKDesign
