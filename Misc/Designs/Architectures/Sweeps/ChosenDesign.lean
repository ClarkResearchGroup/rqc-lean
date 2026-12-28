import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.Design
import Misc.Designs.StrongKDesign.Chosen.HeadlineStatement

/-!
# Strong `k`-designs from a designed schedule, constant depending on `k`

* `chosenDesignGap : ChosenDesignGap`, from `chosenDesign`
  (`Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Design.lean`).
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

/-- **The same with a constant that may depend on `k`.** -/
theorem chosenDesignGap : ChosenDesignGap := by
  intro q k Δ hq hk
  obtain ⟨C, hC, H⟩ := chosenDesign q Δ hq
  refine ⟨C, hC, fun n G _ hn hconn hΔ ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ := H k n G hk hn hconn hΔ ε hε hε1
  exact ⟨L, R, S, hS, hadj, hR, herr.isStrongDesign⟩

end Chosen

end StrongKDesign

end
