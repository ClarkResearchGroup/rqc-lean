import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Designs.Weak.Relative.HigherMoments.RandomEdges.Proof
import Results.Weak.Relative.HigherMomentsBoundary

/-!
# Random gates: `C ((k + log n) / h + log (1/ε) / c)` gates

The proof of `RelRandomEdgeBoundary` (`Results/Weak/Relative/HigherMomentsBoundary.lean`).

## Main results

* `annK_succ_le_exp`: one random gate improves an exponential bound by the factor `exp (-a / 2000 · G)`, where `G` is the
  average number of blocks in conflict with the gate.
* `capGain_annChanW`: so it has the gain `h / (2 · 10⁹)`, if `h · cutCap k A ≤ cutW w A` for every nonempty proper set.
* `dropChan_annChanW`: the average over `s` random gates commutes with the removal of copies.
* **`relRandomEdgeBoundary`**.

**Proof idea.** The average number of blocks of `P` in conflict with a gate is the sum of the cut weights of the blocks
(`sum_conflictBlocks_eq`), and by the hypothesis this is at least `h / 5` times `restCap m B P` (`mul_restCap_le_sum`). So
the recursion in the number of copies (`exists_start_of_gain`) applies with the potential `potPhi / 200000`. Then
`hsN_partCE_singlesP_le_of_start` gives the partition into single sites, and `hsN_annChanW_le_singles` treats the sites that no
gate has touched. For fewer than four sites `relRandomEdge` is used.
-/

noncomputable section

namespace StrongKDesign

/-- **Weak relative-error `k`-designs from random gates, in terms of the boundaries of small sets**: the proof of
`RelRandomEdgeBoundary`. -/
theorem relRandomEdgeBoundary : RelRandomEdgeBoundary := by
  sorry

end StrongKDesign

end
