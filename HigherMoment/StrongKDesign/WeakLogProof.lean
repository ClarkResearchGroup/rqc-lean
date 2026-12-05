import StrongKDesign.WeakLogStatement
import StrongKDesign.Middle.OrdinaryLog
import StrongKDesign.Middle.PathGapSanity

/-!
# Weak additive-error `k`-designs from `g`-sweeps and from brickwork in depth `O(log(n/ε))`: proofs

Proofs of the Statement Props of `StrongKDesign/WeakLogStatement.lean`. A weak `k`-design needs only the ordinary
sectors `(p, 0)`, `p ≤ k`. There the multiplicative factorization of `StrongKDesign/RandomEdge/PathFactor.lean` gives a
relaxation step `x_{s+1} ≤ c (x_s − x_{s+1})` for `x_s = D(ρ_s‖Eρ_s)` with a rate `c` that does not depend on the
number of sites and with no additive term (`StrongKDesign/Middle/OrdinaryLog.lean`):
* `g`-sweeps: the schedule is a prefix followed by a `SweepSeq` (`exists_sweepSeq`), and `secLe_ordinary_arb_log`
  (rate `3 arbK4 · pfCpath · arbPsweep = randTreeC · arbPsweep`) applies;
* brickwork: `secLe_ordinary_log` (rate `pfCpath · midPsweep = randEdgeCpath · midPsweep`).
With the index bound `x_0 ≤ 2 k n log q` and the target `2ε²`, `N ≥ (1 + c) log(k n log q / ε²)` sweeps give
`D(Φρ‖EΦρ) ≤ 2ε²`, and quantum Pinsker (`parErrLe_lawAvg_of_Drel`) gives the parallel error `≤ ε`. There is no case
split on the system size and no tile length.

## Main results

* `weakGSweepLog_explicit`, `weakGSweepLogGap : WeakGSweepLogGap`.
* `weakBrickworkLog_explicit`, `weakBrickworkSweepsLogGap : WeakBrickworkSweepsLogGap`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The sweep counts -/

section Counts

variable {n q k g L D : ℕ} {Δ ε : ℝ}

/-- The logarithm of the recursion at the target `τ = 2ε²` is the logarithm of the sweep counts. -/
theorem weakLog_arg_eq (X ε : ℝ) : 2 * (k : ℝ) * X * Real.log q / (2 * ε ^ 2) = (k : ℝ) * X * Real.log q / ε ^ 2 := by
  rw [show 2 * (k : ℝ) * X * Real.log q = 2 * ((k : ℝ) * X * Real.log q) by ring]
  exact mul_div_mul_left _ _ two_ne_zero

/-- `log(k X log q / ε²) > 0` for `X ≥ 2`, `q ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1/2`. -/
theorem weakLog_log_pos (hq : 2 ≤ q) (hk : 1 ≤ k) {X : ℝ} (hX : 2 ≤ X) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < Real.log ((k : ℝ) * X * Real.log q / ε ^ 2) := by
  apply Real.log_pos
  rw [lt_div_iff₀ (pow_pos hε 2)]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := half_le_log_q hq
  have h1 : 2 ≤ (k : ℝ) * X := by nlinarith
  have h2 : 1 ≤ (k : ℝ) * X * Real.log q := by nlinarith
  have h3 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  linarith

theorem le_weakLogNarb (n q k g : ℕ) (Δ ε : ℝ) :
    (1 + 3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g) *
      Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / (2 * ε ^ 2)) ≤ weakLogNarb n q k g Δ ε := by
  rw [weakLog_arg_eq]
  exact Nat.le_ceil _

theorem le_weakLogNmid (L D q k : ℕ) (Δ ε : ℝ) :
    (1 + pfCpath q k Δ * midPsweep D q k) *
      Real.log (2 * (k : ℝ) * (L : ℝ) ^ D * Real.log q / (2 * ε ^ 2)) ≤ weakLogNmid L D q k Δ ε := by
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
  intro n q k g M S ε hn hq hk hε hε2 hgap hS
  exact weakGSweepLog_explicit hgap (pathGapGe_pathGap q k) hn hq hk hε hε2 S hS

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
  intro L D q k s M σ S ε hD hL hq hk hε _ hgap hσ hS hN
  exact weakBrickworkLog_explicit hgap (pathGapGe_pathGap q k) hD hL hq hk hε hσ S hS hN

end StrongKDesign
