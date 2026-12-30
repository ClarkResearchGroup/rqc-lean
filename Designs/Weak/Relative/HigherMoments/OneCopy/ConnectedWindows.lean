import Designs.Weak.Relative.HigherMoments.Merging.Iterate
import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates

/-!
# Small weights decay in connected windows

If every window connects all sites, then a small weight of the form `w (number of blocks - 1)` decreases exponentially
in the number of windows. No other property of the windows is used. This is the condition `FineDecay` of the criterion
for the size `extraBlocks`; it is applied to the star.

* **`exists_fineDecay_of_isWindow`**.

**Proof idea.** Every nonempty block of a partition with at least two blocks is in conflict with a gate of the window.
By `window_claim` a window lowers the exponent `a potPhi P` by `a / 58` for every block, so it lowers the difference
to the value for one block by a constant factor. The potential `potPhi` is between a quarter of the number of blocks
and the number of blocks (`nBlocks_le_potPhi`, `potPhi_le`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem exists_fineDecay_of_isWindow : ∃ a₀ K ζ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧ 1 ≤ K ∧ 0 ≤ ζ ∧ ζ < 1 ∧
    ∀ {n q : ℕ} {Ws : List (List (Edge n))}, 2 ≤ q → 1 ≤ n → (∀ B ∈ Ws, IsWindow B) →
      FineDecay q extraBlocks a₀ K ζ Ws := by
  sorry

end StrongKDesign

end
