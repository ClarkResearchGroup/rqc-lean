import Misc.Designs.StrongKDesign.WeakLogStatement
import Misc.Designs.StrongKDesign.Middle.OrdinaryLog
import Misc.Designs.Architectures.Brickwork.WeakLogProof
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog

/-!
# Weak additive-error `k`-designs from `g`-sweeps in depth `O(log(n/ε))`, tree comparison: proof

Proof of `WeakGSweepLogGap` (`Misc/Designs/StrongKDesign/WeakLogStatement.lean`), split from
`Misc/Designs/Architectures/Brickwork/WeakLogProof.lean`. The schedule is a prefix followed by a `SweepSeq` (`exists_sweepSeq`), and
`secLe_ordinary_arb_log` (`Misc/Designs/StrongKDesign/Middle/OrdinaryLog.lean`, rate
`3 arbK4 · pfCpath · arbPsweep = randTreeC · arbPsweep`) applies. With the index bound `x_0 ≤ 2 k n log q` and the
target `2ε²`, `N ≥ (1 + c) log(k n log q / ε²)` windows give `D(Φρ‖EΦρ) ≤ 2ε²`, and quantum Pinsker
(`parErrLe_lawAvg_of_Drel`) gives the parallel error `≤ ε`.

## Main results

* `le_weakLogNarb`, `one_le_weakLogNarb`: the window count.
* `weakGSweepLog_explicit`, `weakGSweepLogGap : WeakGSweepLogGap`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The window count -/

section Counts

variable {n q k g : ℕ} {Δ ε : ℝ}

theorem le_weakLogNarb (n q k g : ℕ) (Δ ε : ℝ) :
    (1 + 3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g) *
      Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / (2 * ε ^ 2)) ≤ weakLogNarb n q k g Δ ε := by
  rw [weakLog_arg_eq]
  exact Nat.le_ceil _

theorem one_le_weakLogNarb (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hΔ : 0 < Δ) :
    1 ≤ weakLogNarb n q k g Δ ε := by
  have hC : 0 ≤ randTreeC q k Δ :=
    show 0 ≤ 3 * arbK4 q k Δ * pfCpath q k Δ from
      mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four (by omega) hΔ)))
        (pfCpath_nonneg (by omega) hΔ)
  have hc : 0 ≤ randTreeC q k Δ * arbPsweep q k g := mul_nonneg hC arbPsweep_nonneg
  exact Nat.ceil_pos.2 (mul_pos (by linarith) (weakLog_log_pos hq hk (by exact_mod_cast hn) hε hε2))

end Counts

/-! ## The theorems -/

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows, explicit form.** Given a lower bound `Δ > 0` on the
path gap, a schedule on `n ≥ 2` sites with `weakLogNarb n q k g Δ ε` windows that are `g`-sweeps has weak `k`-error
at most `ε`. -/
theorem weakGSweepLog_explicit {n q k g M : ℕ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (S : Fin M → Edge n)
    (hS : HasWindows S (weakLogNarb n q k g Δ ε) (IsGSweep g)) : WeakErrLe (lawAvg (q := q) S) k ε := by
  intro p hpk
  refine parErrLe_lawAvg_of_Drel S p 0 hε.le (secLe_two_sq_iff.mp ?_)
  obtain ⟨x, Sq, hx⟩ := exists_sweepSeq (one_le_weakLogNarb hq hk hn hε hε2 hΔ) hS
  rw [hx]
  exact secLe_ordinary_arb_log hq hk hn hΔ hgap (Or.inr rfl) (by omega) (mul_pos two_pos (pow_pos hε 2)) x Sq
    (le_weakLogNarb n q k g Δ ε)

/-- **Weak `k`-designs from `g`-sweeps, `O(log(n/ε))` windows.** -/
theorem weakGSweepLogGap : WeakGSweepLogGap := by
  intro n q k g M S ε hn hq hk hε hε2 hS
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact weakGSweepLog_explicit hgap (pathGapGe_pathGap q k) hn hq hk hε hε2 S hS

end StrongKDesign
