import Architectures.Sweeps.Profile
import Architectures.Sweeps.ProfileStatement
import Architectures.TwoDesign
import StrongDesign.Core.BlockProof
import StrongDesign.ProofMeasurable
import StrongKDesign.Bridge2
import StrongKDesign.Middle.SweepMiddle
import Misc.Architectures.Sweeps.ProfileStatement
import Misc.StrongKDesign.Middle.SweepMiddle
import Misc.StrongKDesign.SweepStatement

/-!
# Two copies on any connected graph: proofs from the edge boundaries: superseded part

Declarations moved from `Designs/Architectures/Sweeps/Profile.lean`; what the main line still uses is there.

## Main declarations

* `profileSweepK`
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
