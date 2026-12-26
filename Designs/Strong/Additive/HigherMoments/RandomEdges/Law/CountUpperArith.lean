import Designs.Strong.Additive.HigherMoments.Criteria.ReversedCircuit
import Designs.Model.TwoCopies
import Designs.Model.MiddleStatement
import RqcLean.Channel.Index
import Designs.Model.Compose
import Designs.Model.ErrorStatement
import Designs.Model.ChoiAdaptive
import Designs.Model.Windows
import Designs.Model.GraphWindowStatement
import Designs.Strong.Additive.HigherMoments.Criteria.RouteConstants
import Results.Constants
import Designs.Constants.AnyGraph
import Designs.KCopies.Step3RegionsToAll.Bisection
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.EdgeSums
import Designs.Model.GraphWeightStatement

/-!
# Arithmetic for the 2-design count of random edges

Facts about `reChat` and `reT2` (`Designs/Model/GraphWeightStatement.lean`). No operators appear in this file.

* `reChat_pos`, `randTreeC_pos`: positivity.
* `le_of_reT2_le`: a block of `T ≥ reT2` gates has `T ≥ (34/(h/E)) log (2n/η)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k d E : ℕ} {h Δ θ ε : ℝ}

/-! ## Theorem RE: rates and counts -/

theorem randTreeC_pos (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 < randTreeC q k Δ := by
  have hP : 0 < randEdgeCpath q k Δ := by
    rw [randEdgeCpath_eq]
    exact pfCpath_pos (by omega) hΔ
  unfold randTreeC
  exact mul_pos (mul_pos (by norm_num) (arbK4_pos q k hΔ)) hP

theorem reChat_pos (hh : 0 < h) (hn : 1 ≤ n) (hE : 0 < E) : 0 < reChat n E h := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : (0 : ℝ) < E := by exact_mod_cast hE
  unfold reChat
  positivity

/-- A block of `T ≥ reT2` gates meets the strong 2-design time of the cut constant `h/E`. -/
theorem le_of_reT2_le {η : ℝ} {T : ℕ} (hT : reT2 n q E h η ≤ T) :
    34 / (h / E) * Real.log (2 * n / η) ≤ T := by
  rw [div_div_eq_mul_div, mul_div_assoc]
  have hT' : (reT2 n q E h η : ℝ) ≤ T := Nat.cast_le.2 hT
  unfold reT2 at hT'
  exact (Nat.le_ceil _).trans hT'

end StrongKDesign

end
