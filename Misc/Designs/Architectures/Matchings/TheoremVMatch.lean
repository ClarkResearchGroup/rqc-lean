import Designs.TwoCopies.WeightFunction.WeightRandomBlocksUnit
import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer
import Misc.Designs.Architectures.Matchings.MatchingLayer
import Misc.Designs.StrongDesign.TheoremVCor
import Misc.Designs.StrongDesign.TheoremVStatement

/-!
# Random perfect-matching layers

Note: `Designs/TwoCopies/note/theorem_v.md`, Section 4c (averaged form).

## Main results

* `randomMatchings : RandomMatchings`, from `randomMatchings_of` and Lemma C(c) (`matchingLayerMean`).
-/

namespace StrongDesign

/-- Independent uniformly random perfect-matching layers: `E alpha ≤ n² (1 − c/(4(1 + m₀)))^L`. -/
theorem randomMatchings : RandomMatchings := randomMatchings_of matchingLayerMean

end StrongDesign
