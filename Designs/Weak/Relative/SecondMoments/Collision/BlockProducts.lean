import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# Signs cost a constant factor per block

`abs_act_blockProd_le`: after any schedule, the value of a product of `k` coloured blocks at any label is at most
`((q+1)/(q-1))^k` times its value at `plus`. A gate maps such a product to a combination, with nonnegative coefficients,
of products with at most as many blocks (rules R1 to R5 of `r2_conjI_prove.md`).
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

theorem abs_act_blockProd_le (hq : 1 < q) (S : List (Gate n)) (L : List (Bool × Finset (Fin n)))
    (hd : L.Pairwise fun p p' => Disjoint p.2 p'.2) (b : Config n) :
    |act q S (blockProd q L) b| ≤ signCost q ^ L.length * act q S (blockProd q L) plus := by sorry

end BlockEquilibration.Collision

end
