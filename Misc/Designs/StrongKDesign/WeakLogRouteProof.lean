import Misc.Designs.StrongKDesign.WeakLogStatement
import Misc.Designs.StrongKDesign.WeakLogCount
import Misc.Designs.StrongKDesign.WeakLogRouteStatement
import Misc.Designs.StrongKDesign.Middle.OrdinaryRoute
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.EdgeSums
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog

/-!
# Weak `k`-designs from `g`-sweeps in depth `O(log(n/ε))`, routed comparison

Proof of `WeakGSweepLogGapR` from the ordinary sectors (`secLe_ordinary_arb_logR`,
`Misc/Designs/StrongKDesign/Middle/OrdinaryRoute.lean`) and quantum Pinsker. Also compares the routed window count
`weakLogNarbR`
(`Misc/Designs/StrongKDesign/WeakLogRouteStatement.lean`) with the tree count `weakLogNarb` (`Misc/Designs/StrongKDesign/WeakLogStatement.lean`).

## Main results

* `weakGSweepLog_explicitR`, **`weakGSweepLogGapR : WeakGSweepLogGapR`**.
* `weakLogNarbR_le_weakLogNarb`: the routed count is smaller for `k ≥ 2`, `0 < Δ ≤ 1`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ : ℝ}

theorem le_weakLogNarbR (n q k g : ℕ) (Δ ε : ℝ) :
    (1 + 66 * pfCpath q k Δ * arbPsweep q k g) *
      Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / (2 * ε ^ 2)) ≤ weakLogNarbR n q k g Δ ε := by
  rw [weakLog_arg_eq]
  exact Nat.le_ceil _

theorem one_le_weakLogNarbR {ε : ℝ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hΔ : 0 < Δ) : 1 ≤ weakLogNarbR n q k g Δ ε := by
  have hc : 0 ≤ 66 * randEdgeCpath q k Δ * arbPsweep q k g :=
    mul_nonneg (mul_nonneg (by norm_num) (pfCpath_nonneg (by omega) hΔ)) arbPsweep_nonneg
  exact Nat.ceil_pos.2 (mul_pos (by linarith) (weakLog_log_pos hq hk (by exact_mod_cast hn) hε hε2))

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows, routed, explicit form.** Given a lower bound `Δ > 0`
on the path gap, a schedule on `n ≥ 2` sites with `weakLogNarbR n q k g Δ ε` windows that are `g`-sweeps has weak
`k`-error at most `ε`. -/
theorem weakGSweepLog_explicitR {M : ℕ} {ε : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (S : Fin M → Edge n)
    (hS : HasWindows S (weakLogNarbR n q k g Δ ε) (IsGSweep g)) : WeakErrLe (lawAvg (q := q) S) k ε := by
  intro p hpk
  refine parErrLe_lawAvg_of_Drel S p 0 hε.le (secLe_two_sq_iff.mp ?_)
  obtain ⟨x, Sq, hx⟩ := exists_sweepSeq (one_le_weakLogNarbR hq hk hn hε hε2 hΔ) hS
  rw [hx]
  exact secLe_ordinary_arb_logR hq hk hn hΔ hgap (Or.inr rfl) (by omega) (mul_pos two_pos (pow_pos hε 2)) x Sq
    (le_weakLogNarbR n q k g Δ ε)

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows, routed count.** -/
theorem weakGSweepLogGapR : WeakGSweepLogGapR := by
  intro n q k g M S ε hn hq hk hε hε2 hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact weakGSweepLog_explicitR hgap (pathGapGe_pathGap q k) hn hq hk hε hε2 S hS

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
