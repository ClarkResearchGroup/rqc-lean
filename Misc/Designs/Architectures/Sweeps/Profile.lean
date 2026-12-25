import Designs.Strong.Additive.SecondMoments.Sweeps.Profile
import Designs.Strong.Additive.SecondMoments.Sweeps.ProfileStatement
import Designs.Strong.Additive.SecondMoments.Architectures
import Designs.TwoCopies.ConflictCounts.BlockCriterionProof
import Designs.TwoCopies.MeasurableError.Proof
import Designs.Model.TwoCopies
import Designs.Graphs.TiledSweeps
import Misc.Designs.Architectures.Sweeps.ProfileStatement
import Misc.Designs.StrongKDesign.Middle.SweepMiddle
import Misc.Designs.StrongKDesign.SweepStatement

/-!
# Strong `k`-designs from consecutive sweeps of any connected graph, from the edge boundaries

The part of `Designs/Strong/Additive/SecondMoments/Sweeps/Profile.lean` that the main line does not use.

## Main results

* **`profileSweepK`**: `ProfileSweepK`, from `sweepDesignK` with the count `boundaryR₂` for `k = 2` (`profileK2`).
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-! ## The strong 2-design -/

/-- **`ProfileSweepK` holds.** -/
theorem profileSweepK : ProfileSweepK := by
  intro n q k g Δ ε G _ R M S hn hq hg hk hε0 hε1 hG hdeg hS hR
  exact sweepDesignK n q k g ε G (GraphSweep G g) (boundaryR₂ Δ G) R M S hn hq hg hk hε0 hε1 hG (fun _ h => h)
    (K2Windows.tiled fun ε' h0 h1 R M S hS hR =>
      profileK2 n q Δ G hn hq hG hdeg ε' h0 h1 R M S (hasWindows_mono hS fun _ hB => hB.1.2) hR)
    hS hR

end StrongKDesign

end
