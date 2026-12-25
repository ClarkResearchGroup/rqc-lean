import PathGap.Main

/-!
# The norm of the brickwork layer operator

Let `E_even` and `E_odd` be the layer twirls on `n` sites and `t` copies, and `G` the global twirl.

## Main result

* **`brickworkTheorem`**: for `q ≥ 3`, `t ≥ 2`, `n ≥ 2` the norm `‖E_even E_odd − G‖` is equal to
  `2 overlap(q) cos (π / n)`.

The upper bound is `brickworkChainTheorem` (`PathGap/Chain.lean`). The lower bound follows from
`pathGapAt_of_brickworkBound`, since the gap of the path Hamiltonian is at most `1 − 2 overlap(q) cos (π / n)`
(`sharpTheorem`).
-/

open Matrix Rqc

noncomputable section

namespace PathGap

/-- **The norm of the brickwork layer operator is `2 overlap(q) cos (π / n)`** for `q ≥ 3`, `t ≥ 2`, `n ≥ 2`. -/
theorem brickworkTheorem : BrickworkTheorem := by
  intro q t n hq ht hn
  refine ⟨⟨?_, brickworkChainTheorem q t (by omega) (threeSiteTheorem q t hq) n hn⟩, fun c hc => ?_⟩
  · have h := two_mul_cos_path_nonneg (N := n - 1) (by omega) (overlap_nonneg q)
    rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h
  · have h := sharpTheorem q t n (by omega) ht hn _ (pathGapAt_of_brickworkBound hc.1 hc.2)
    linarith only [h]

end PathGap

end
