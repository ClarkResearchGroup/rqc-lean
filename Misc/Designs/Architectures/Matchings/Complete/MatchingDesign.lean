import Designs.Strong.Additive.HigherMoments.Matchings.Design
import Misc.Designs.StrongKDesign.Matching.HeadlineStatement

/-!
# Strong `k`-designs from independent random matchings, constant depending on `k`

* `matchingDesignGap : MatchingDesignGap`, from `matchingDesign`
  (`Designs/Strong/Additive/HigherMoments/Matchings/Design.lean`).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from independent random matchings**, with a constant `C` that may depend on `k`. -/
theorem matchingDesignGap : MatchingDesignGap := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := matchingDesign q hq
  exact ⟨C, hC, fun n ε hn hε hε1 T hT => (H k n ε hk hn hε hε1 T hT).isStrongDesign⟩

end StrongKDesign

end
