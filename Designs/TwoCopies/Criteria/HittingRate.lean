import Designs.Model.TwoQueries.SameTypeTimeStatement
import Designs.TwoCopies.Criteria.RandomEdgePowers

/-!
# The contraction constant of the hitting-time argument

The rate `(2p − 1)/p = 1 − 1/q²` of the block contraction for the number of inactive sites
(`Designs/TwoCopies/Criteria/InfluenceDecay.lean`; `inactive` is defined in
`Designs/TwoCopies/VoterReduction/Coins.lean`). The 2-design theorem from a hitting time
(`strongDesignRandomEdgeHit`) is in `Misc/Designs/StrongDesign/RandomEdge/Hit.lean`.

## Main results (namespace `StrongDesign`)

* `coefP_ratio`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {q : ℕ}

theorem coefP_ratio (hq : 1 ≤ q) : (2 * coefP q - 1) / coefP q = 1 - 1 / (q : ℝ) ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold coefP
  field_simp
  ring

end StrongDesign

end
