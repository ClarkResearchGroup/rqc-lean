import Designs.Weak.Relative.HigherMoments.Steps.Corollaries
import Designs.Weak.Relative.HigherMoments.Steps.Proof

/-!
# Random gates: `C ((k + log n) / h + log (1/ε) / c)` gates

## Main results

* **`relRandomEdgeBoundary : RelRandomEdgeBoundary`** (`Results/Weak/Relative/HigherMomentsBoundary.lean`), a special
  case of `RelIndependentSteps`.
-/

noncomputable section

namespace StrongKDesign

/-- **Weak relative-error `k`-designs from random gates, in terms of the boundaries of small sets**: the proof of
`RelRandomEdgeBoundary`. -/
theorem relRandomEdgeBoundary : RelRandomEdgeBoundary := relRandomEdgeBoundary_of_steps relIndependentSteps

end StrongKDesign

end
