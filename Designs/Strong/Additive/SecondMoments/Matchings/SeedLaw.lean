import Designs.Model.MatchingStatement
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.Strong.Additive.SecondMoments.Matchings.TwoQuery

/-!
# The two-copy seed for independent random matchings

`T ≥ 136 log(2n/z)` layers form a strong `z`-approximate 2-design (`twoDesignMatchings`). The error for one query to `U` in
parallel with one query to its conjugate is the error of a particular two-query experiment, so it is at most `z` too.

## Main result

* `matchingSeed : MatchingSeed`, with the constant `136` for every `q`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem matchingSeed : MatchingSeed := by
  intro q hq
  have : NeZero q := ⟨by omega⟩
  refine ⟨136, by norm_num, fun n z hn hz hz1 T hT => ?_⟩
  have h := (ApproxDesign.isStrongDesign_matchingSchedule_iff T 2 z).1 (twoDesignMatchings n q z T hq hn hz hz1 hT)
  refine ⟨h, ?_⟩
  rw [← randLaw_concat_matchingBlock]
  exact k2w_parErrLe11 (k2wMeasErrLe_randLaw (sErrLe_matchLaw_two_iff.1 h))

end StrongKDesign

end
