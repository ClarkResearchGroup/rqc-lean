import Designs.Strong.Additive.SecondMoments.Sweeps.ProfileStatement
import Designs.Graphs.ExpansionStatement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.WindowsStatement
import Designs.Model.SweepStatement
import Misc.Designs.StrongKDesign.SweepStatement

/-!
# Two copies on any connected graph: edge boundaries: superseded part

The part of `Designs/Strong/Additive/SecondMoments/Sweeps/ProfileStatement.lean` that the main line does not use.

## Main declarations

* `ProfileSweepK`: strong `k`-designs from consecutive graph sweeps, with `boundaryR₂` as the count for `k = 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- Strong `k`-designs from consecutive sweeps, with the edge-boundary count for `k = 2`. -/
def ProfileSweepK : Prop :=
  ∀ (n q k g Δ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) →
    HasWindows S 1 (Tiled R (GraphSweep G g)) → sweepR (boundaryR₂ Δ G) n q k g (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
