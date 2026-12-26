import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import RqcLean.Channel.Index
import Designs.Model.Compose
import Designs.Model.ErrorStatement
import Designs.Model.ChoiAdaptive
import Designs.Model.Windows
import Designs.Model.RandomEdgeUniform
import Designs.Model.RandomEdgeSchedule
import Designs.Strong.Additive.HigherMoments.RandomEdges.Arith
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step3RegionsToAll.Ordinary
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Mixed
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.MinCutLaw
import Designs.Model.RandomEdgeErrors
import Designs.CutBounds.OneCut
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step4PairsAreRare.Filter
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SectorStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.SmallSystems
import Designs.KCopies.Averages.TwoSites

/-!
# Random edges of any connected graph: from relative entropy to the error

The file also collects the imports for the step on inputs without global pairs (`LogLog/StartState.lean`).

## Main results

* `ml_sqrt_midTmin_le`: a relative entropy of at most `midTmin k δ` gives an error of at most `δ` by Pinsker's
  inequality, `√(midTmin k δ / 2) ≤ δ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

/-- `√(midTmin k δ / 2) ≤ δ`. -/
theorem ml_sqrt_midTmin_le {δ : ℝ} (hδ : 0 < δ) : √(midTmin k δ / 2) ≤ δ := by
  refine Real.sqrt_le_iff.mpr ⟨hδ.le, ?_⟩
  have h := midTmin_le_midT (k := k) hδ
  unfold midT at h
  linarith

end StrongKDesign

end
