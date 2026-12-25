import Designs.Strong.Relative.Matchings.Count
import Results.Strong.Relative

/-!
# Strong relative-error `k`-designs from random matchings, for many sites

`exists_matchingRelDesign_moment` (`Count.lean`) in the form of `Results/Strong/Relative.lean`. The values of the moment
`gateTraceMoment` of a two-site gate, on which the number of layers depends, are in `Designs/Strong/Relative/Layers/GateMoment.lean`.

## Main results

* **`matchingRelDesign : MatchingRelDesign`**.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

/-- **Strong relative-error `k`-designs from random matchings, for many sites.** -/
theorem matchingRelDesign : MatchingRelDesign := fun _ _ hq hr hr1 => exists_matchingRelDesign_moment hq hr hr1

end StrongKDesign

end
