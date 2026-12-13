import Misc.StrongKDesign.WeakLogStatement
import StrongKDesign.WeakLogRouteProof

/-!
# Weak `k`-designs from `g`-sweeps: the routed count against the tree count

Split from `StrongKDesign/WeakLogRouteProof.lean`. Compares the routed window count `weakLogNarbR`
(`StrongKDesign/WeakLogRouteStatement.lean`) with the tree count `weakLogNarb` (`Misc/StrongKDesign/WeakLogStatement.lean`).

## Main results

* `weakLogNarbR_le_weakLogNarb`: the routed count is smaller for `k ≥ 2`, `0 < Δ ≤ 1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ : ℝ}

/-- **The routed count is smaller**: `weakLogNarbR ≤ weakLogNarb` for `q ≥ 2`, `k ≥ 2`, `0 < Δ ≤ 1`, `0 < ε ≤ 1/2`
(`3 arbK4 q k Δ ≥ 66` there). -/
theorem weakLogNarbR_le_weakLogNarb {ε : ℝ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) : weakLogNarbR n q k g Δ ε ≤ weakLogNarb n q k g Δ ε := by
  have hK4 : 22 ≤ arbK4 q k Δ := by
    unfold arbK4
    have hl2 := Real.log_two_gt_d9
    have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hnum0 : 0 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by nlinarith
    have hnum : 18 ≤ 2 * Real.log 4 + 16 * (k : ℝ) * Real.log q := by nlinarith
    have hdiv := le_div_self hnum0 hΔ hΔ1
    linarith
  have hC : 0 ≤ pfCpath q k Δ := pfCpath_nonneg (by omega) hΔ
  have hP := arbPsweep_nonneg (q := q) (k := k) (g := g)
  have hL := weakLog_log_pos (k := k) (ε := ε) hq (by omega : 1 ≤ k) (by exact_mod_cast hn : (2 : ℝ) ≤ n) hε hε2
  have hle : 66 * randEdgeCpath q k Δ * arbPsweep q k g ≤ randTreeC q k Δ * arbPsweep q k g := by
    rw [randTreeC, randEdgeCpath_eq]
    have hCP : 0 ≤ pfCpath q k Δ * arbPsweep q k g := mul_nonneg hC hP
    nlinarith
  unfold weakLogNarbR weakLogNarb
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hL.le)

end StrongKDesign
