import Designs.Weak.Relative.HigherMoments.Criteria.Proof
import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Merging.CappedRecursion
import Results.Weak.Relative.HigherMomentsBoundary

/-!
# Fixed circuits that contain every edge of a graph: `C (Δ (k + log n) / h + log (1/ε))` windows

The proof of `RelWindowsBoundary` (`Results/Weak/Relative/HigherMomentsBoundary.lean`).

## Main results

* `crossE G P`: the number of edges of `G` between different blocks of the partition `P`.
* `window_claim_edges`: with the potential `Φ + δ crossE G P`, `δ = 1 / (1500 Δ)`, a further gate list lowers an exponential
  bound by the factor `exp (-a δ u)`, where `u` is the number of edges of `G` that occur in the list and join different
  blocks of `P`.
* `capGain_window`: so a window that contains every edge of `G` has the gain `c h / Δ`.
* **`relWindowsBoundary`**.

**Proof idea.** Read the gates of the window from the one that is nearest to the twirls of the blocks. If a gate joins two
blocks of `P` and they merge, then an edge that no longer joins different blocks has left `crossE`, which pays for it. If
they split, then the partition becomes finer, at most `2 Δ` edges are added to `crossE`, and the decrease of `Φ` pays for
them. A window that contains every edge has `u = crossE G P`, which is half of the sum of the boundaries of the blocks. So
the recursion in the number of copies (`exists_start_of_gain`) applies. One more window removes the term `δ crossE G P` from
the exponent, and `hsN_partCE_singlesP_le_of_start` gives the partition into single sites.
-/

noncomputable section

namespace StrongKDesign

/-- **Fixed circuits that contain every edge of a graph**: the proof of `RelWindowsBoundary`. -/
theorem relWindowsBoundary : RelWindowsBoundary := by
  sorry

end StrongKDesign

end
