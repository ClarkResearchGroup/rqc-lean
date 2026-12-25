import Designs.Model.MinCutDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Middle
import Designs.Strong.Additive.HigherMoments.RandomEdges.NoGlobalPair
import Results.Definitions.Laws
import Misc.Designs.StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# The matched middle for random edges at a general target accuracy: superseded part

The part of `Designs/Strong/Additive/HigherMoments/RandomEdges/Middle.lean` that the main line does not use.

## Main declarations

* `mlAM_eq_mlAMK`
* `mlM_eq_mlMK`
* `mlMidC_eq_mlMidCK`
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ τ K : ℝ}

/-! ## The old constants -/

theorem mlM_eq_mlMK (k : ℕ) : mlM k = mlMK k (maK k) := rfl

theorem mlAM_eq_mlAMK (q k : ℕ) (Δ : ℝ) : mlAM q k Δ = mlAMK q k Δ (maK k) := rfl

theorem mlMidC_eq_mlMidCK (q k : ℕ) (Δ : ℝ) : mlMidC q k Δ = mlMidCK q k Δ (maK k) := rfl

end StrongKDesign

end
