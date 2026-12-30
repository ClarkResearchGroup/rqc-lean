import Designs.Weak.Relative.HigherMoments.ChainGap.WindowBound
import Designs.Weak.Relative.SecondMoments.BrickworkExtremal

/-!
# Brickwork is extremal on an open chain, for every number of copies: proof

Proof of `BrickworkExtremalChain` (`Statement.lean`). Let `μ = 2q/(q² + 1) · cos(π/n)`. A bound `c` for one period of
brickwork on `k ≥ 2` copies satisfies `μ ≤ c` (`twoCopyRate_le_of_sqNorm`), and every list of gates on neighbouring
sites that connects all sites has the bound `μ` (`chainWindowGap`).

## Main result

* **`brickworkExtremalChain : BrickworkExtremalChain`**.
-/

noncomputable section

namespace StrongKDesign

/-- **Brickwork is extremal on an open chain, for every number of copies**: the proof of `BrickworkExtremalChain`. -/
theorem brickworkExtremalChain : BrickworkExtremalChain := fun q n k s _ hqk hk hn hc h L S hC hW R _ _ X =>
  (chainWindowGap q n k L S hqk hn hC hW R X).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (twoCopyRate_nonneg hn) (twoCopyRate_le_of_sqNorm (by omega) hn hk s hc h) 2) (hsN_nonneg X))

end StrongKDesign

end
