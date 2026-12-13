import Misc.StrongKDesign.WeakRandomEdgeStatement
import StrongKDesign.RandomEdge.Assembly

/-!
# Weak `k`-designs from i.i.d. random edges, spanning-tree form: proof

Split from `StrongKDesign/RandomEdge/Assembly.lean`, which keeps `weakErrLe_iidLawW_of_tree`. The headline
`WeakRandomEdgeTreeGap` (`Misc/StrongKDesign/WeakRandomEdgeStatement.lean`) is that lemma at `Δ = pathGap q k`.

## Main results

* `weakRandomEdgeTreeGap : WeakRandomEdgeTreeGap`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem weakRandomEdgeTreeGap : WeakRandomEdgeTreeGap := by
  intro n q k w B b T ε hn hq _ hε hw0 hw1 hB hnd hb hbw hΔ hT
  exact weakErrLe_iidLawW_of_tree hq hΔ (pathGapGe_pathGap q k) hn hw0 hw1 hB hnd hb hbw hε hT

end StrongKDesign
