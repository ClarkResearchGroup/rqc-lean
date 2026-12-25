import Designs.Strong.Additive.HigherMoments.Criteria.WindowBounds
import Designs.Graphs.VirtualPathExists
import Designs.Strong.Additive.HigherMoments.Criteria.OneState
import Designs.Strong.Additive.HigherMoments.Criteria.Ordinary
import Designs.Strong.Additive.HigherMoments.Criteria.MixedSectors
import Designs.Strong.Additive.HigherMoments.Criteria.AdditiveGluing
import Designs.Strong.Additive.HigherMoments.Criteria.Coherence
import Designs.KCopies.Step2GatesToRegion.PathGapBasic

/-!
# The rate `arbA0R` of the routed comparison

Arithmetic facts about `arbA0R` (`Designs/Constants/RoutedSweepStatement.lean`), the rate of the per-window bounds of
`Designs/Strong/Additive/HigherMoments/Criteria/WindowBounds.lean` (virtual pairs routed along tree paths, constant `33`
in place of `arbK4`). The middle theorem that uses this rate is `middleGSweep_pathGapP` (`Middle.lean`); the version
with the count `NarbR` is in `Misc/Designs/StrongKDesign/MiddleArbRoute.lean`.

## Main results

* `arbA0R_nonneg`;
* `thirtyThree_le_arbK4`: `33 ≤ arbK4 q k Δ` for `q ≥ 2`, `k ≥ 3`, `0 < Δ ≤ 1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ θ : ℝ}

theorem arbA0R_nonneg (hq : 2 ≤ q) (hΔ : 0 < Δ) : 0 ≤ arbA0R n q k g Δ θ := by
  unfold arbA0R
  have h1 := arbKblk_ge_four (n := n) (k := k) (θ := θ) hq hΔ
  have h2 := arbPsweep_nonneg (q := q) (k := k) (g := g)
  have h3 : 0 ≤ arbKblk n q k Δ θ := by linarith
  positivity

/-- `arbK4 q k Δ ≥ 33` for `q ≥ 2`, `k ≥ 3`, `0 < Δ ≤ 1`. -/
theorem thirtyThree_le_arbK4 (hq : 2 ≤ q) (hk : 3 ≤ k) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : 33 ≤ arbK4 q k Δ := by
  unfold arbK4
  have hl2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hnum0 : 0 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by nlinarith
  have hnum : 29 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by nlinarith
  have hdiv := le_div_self hnum0 hΔ hΔ1
  linarith

end StrongKDesign
