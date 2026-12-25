import Misc.Designs.Architectures.Brickwork.WeakLogStatement
import Misc.Designs.StrongKDesign.WeakLogCount
import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog
import Designs.KCopies.Step2GatesToRegion.PathGapBasic
import Misc.Designs.StrongKDesign.Middle.PathGapPos
import Misc.Designs.StrongKDesign.MiddleConstStatement

/-!
# Weak additive-error `k`-designs from brickwork in depth `O(log(n/ε))`: proof

Proof of the Statement Prop of `Misc/Designs/Architectures/Brickwork/WeakLogStatement.lean`. A weak `k`-design needs
only the
ordinary sectors `(p, 0)`, `p ≤ k`. There the multiplicative factorization of
`Designs/KCopies/Step3RegionsToAll/Bisection.lean` gives a
relaxation step `x_{s+1} ≤ c (x_s − x_{s+1})` for `x_s = D(ρ_s‖Eρ_s)` with a rate `c` that does not depend on the
number of sites and with no additive term (`Misc/Designs/StrongKDesign/Middle/OrdinaryLog.lean`). For brickwork this is
`secLe_ordinary_log` (rate `pfCpath · midPsweep = randEdgeCpath · midPsweep`).
With the index bound `x_0 ≤ 2 k n log q` and the target `2ε²`, `N ≥ (1 + c) log(k n log q / ε²)` sweeps give
`D(Φρ‖EΦρ) ≤ 2ε²`, and quantum Pinsker (`parErrLe_lawAvg_of_Drel`) gives the parallel error `≤ ε`. There is no case
split on the system size and no tile length.

The count lemmas `weakLog_arg_eq` and `weakLog_log_pos` (`Misc/Designs/StrongKDesign/WeakLogCount.lean`) are shared
with the
`g`-sweep proofs (`Misc/Designs/StrongKDesign/WeakLogRouteProof.lean`, and
`Misc/Designs/StrongKDesign/WeakLogProof.lean` for
`WeakGSweepLogGap`).

## Main results

* `le_weakLogNmid`: the sweep count.
* `weakBrickworkLog_explicit`, `weakBrickworkSweepsLogGap : WeakBrickworkSweepsLogGap`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The sweep counts -/

section Counts

variable {n q k g L D : ℕ} {Δ ε : ℝ}

theorem le_weakLogNmid (L D q k : ℕ) (Δ ε : ℝ) :
    (1 + pfCpath q k Δ * midPsweep D q k) *
      Real.log (2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q / (2 * ε ^ 2)) ≤ weakLogNmid L D q k Δ ε := by
  rw [weakLog_arg_eq]
  exact Nat.le_ceil _

end Counts

/-! ## The theorems -/

/-- **Weak `k`-designs from `D`-dimensional brickwork, `O(log(n/ε))` sweeps, explicit form.** Given a lower bound
`Δ > 0` on the path gap, brickwork of `s ≥ weakLogNmid L D q k Δ ε` sweeps in a brick order has weak `k`-error at
most `ε`, for every `ε > 0`. -/
theorem weakBrickworkLog_explicit {L D q k s M : ℕ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hD : 1 ≤ D)
    (hL : 2 ≤ L) (hq : 2 ≤ q) (hk : 1 ≤ k) (hε : 0 < ε) {σ : ℕ → Fin D × Fin 2}
    (hσ : IsBrickOrder D σ) (S : Fin M → Edge (L ^ D)) (hS : List.ofFn S = brickwork L D (2 * D * s) σ)
    (hN : weakLogNmid L D q k Δ ε ≤ s) : WeakErrLe (lawAvg (q := q) S) k ε := by
  intro p hpk
  refine parErrLe_lawAvg_of_Drel S p 0 hε.le (secLe_two_sq_iff.mp ?_)
  rw [hS]
  have h := secLe_ordinary_log hq hk hL hD hΔ hgap (p := p) (p' := 0) (Or.inr rfl) (by omega) hσ
    (mul_pos two_pos (pow_pos hε 2)) [] ((le_weakLogNmid L D q k Δ ε).trans (Nat.cast_le.mpr hN))
  rwa [List.nil_append] at h

/-- **Weak `k`-designs from `D`-dimensional brickwork, `O(log(n/ε))` sweeps.** -/
theorem weakBrickworkSweepsLogGap : WeakBrickworkSweepsLogGap := by
  intro L D q k s M σ S ε hD hL hq hk hε _ hσ hS hN
  have hgap : 0 < pathGap q k := pathGap_pos hq (by omega)
  exact weakBrickworkLog_explicit hgap (pathGapGe_pathGap q k) hD hL hq hk hε hσ S hS hN

end StrongKDesign
