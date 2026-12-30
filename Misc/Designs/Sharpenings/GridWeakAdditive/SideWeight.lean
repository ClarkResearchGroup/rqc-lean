import Misc.Designs.Sharpenings.GridWeakAdditive.SidePeriod

/-!
# Many periods near a side of the two-dimensional grid

`side_weight_cut_first`, `side_weight_free_first`: `P + 1` periods leave at most `(2/(q² + 1)) ^ (2 P)`, from any set in the
half plane, for both orders of the blocks and both orders of the parities in each block.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run ne hop two_hop_le hop_pos)

/-- **The weight near a side**, the block across the side first. -/
theorem side_weight_cut_first {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) (P : ℕ) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1) :
    run (hop q) (List.replicate (P + 1) (cutBlock p ++ freeBlock p')).flatten ne A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  sorry

/-- **The weight near a side**, the block along the side first. -/
theorem side_weight_free_first {q : ℕ} (hq : 2 ≤ q) (p p' : Fin 2) (P : ℕ) {A : Finset (ℤ × ℤ)} (h0 : ∀ z ∈ A, 0 ≤ z.1) :
    run (hop q) (List.replicate (P + 1) (freeBlock p' ++ cutBlock p)).flatten ne A ≤ (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * P) := by
  sorry

end StrongDesign.GridAdditive.Side

end
