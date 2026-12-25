import StrongKDesign.Middle.MiddleWin
import StrongKDesign.Bridge2
import StrongKDesign.Hyp
import RqcLean.Channel.StrategyDuality
import RqcLean.Channel.TesterPerturb
import RqcLean.Channel.LinkAvg
import RqcLean.Channel.Index
import RqcLean.Channel.CoStrategyConj
import StrongKDesign.Mono
import RqcLean.Channel.Link
import StrongKDesign.Defs
import RqcLean.Channel.EffectFactor
import RqcLean.Channel.TesterRealize
import StrongKDesign.LargeQAdaptive
import RqcLean.Channel.TesterRepresent
import StrongKDesign.ArbProof
import StrongKDesign.Graph.ExpanderSingleLogStatement
import StrongKDesign.MiddleArbPinchConst
import StrongKDesign.MiddleArbConst
import StrongKDesign.Middle.PathFactor
import StrongKDesign.RandomEdge.Assembly
import StrongKDesign.RandomEdge.ExpanderStatement

/-!
# Arithmetic for the 2-design count of random edges

Facts about `reChat` and `reT2` (`StrongKDesign/RandomEdge/ExpanderStatement.lean`). No operators appear in this file.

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
