import StrongKDesign.WeakLogRouteStatement
import StrongKDesign.WeakLogCount
import StrongKDesign.Middle.ArbRoute
import StrongKDesign.RandomEdge.Assembly

/-!
# Weak `k`-designs from `g`-sweeps in depth `O(log(n/ε))`, routed comparison

Proof of `WeakGSweepLogGapR` (`StrongKDesign/WeakLogRouteStatement.lean`). As in the tree comparison of
`Misc/StrongKDesign/Middle/OrdinaryLog.lean`, the per-window bound comes from the path factorization
`D(ρ‖Eρ) ≤ C_path · vEdgeSum` along a virtual order of a spanning tree (`Drel_haarCE_le_pfCpath_vEdgeSum`), but the virtual pairs are now compared with the gates by routing
(`vEdgeSum_chanList_le_route`, `StrongKDesign/Middle/ArbRoute.lean`): `vEdgeSum ≤ 66 · arbPsweep · (S(ρ') − S(ρ))`.

## Main results

* `winBound_treeR`: `WinBound n q g p p' (66 · pfCpath · arbPsweep) 0` in the ordinary sectors;
* `secLe_ordinary_arb_logR`: the ordinary sectors after `(1 + 66 · pfCpath · arbPsweep) log(2 k n log q / τ)` windows;
* `weakGSweepLog_explicitR`, **`weakGSweepLogGapR : WeakGSweepLogGapR`**.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {Δ : ℝ}

/-- **Per-window bound, routed, ordinary sectors.** After every `g`-sweep `B` of `n ≥ 2` sites,
`D(ρ'‖Eρ') ≤ 66 · pfCpath · arbPsweep · (S(ρ') − S(ρ))`, `ρ' = chanList B ρ`. -/
theorem winBound_treeR (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) :
    WinBound n q g p p' (66 * pfCpath q k Δ * arbPsweep q k g) 0 := fun B hB α _ _ ρ hρ htr => by
  have hVP : ∀ B : List (Edge n), IsWindow B → Nonempty (VPath B) := fun _ hB => vPath_exists hn hB
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := Drel_haarCE_le_pfCpath_vEdgeSum p p' α hq hΔ hgap hs hpk hn (hVP B hB.1).some.v hρ' htr'
  have h2 := vEdgeSum_chanList_le_route hVP (by omega) hpk hB α hρ htr
  rw [add_zero]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (pfCpath_nonneg (by omega) hΔ)).trans (le_of_eq ?_))
  ring

/-- **Ordinary sector for `g`-sweeps, one logarithm, routed.** In the sectors `p = 0 ∨ p' = 0`, `p + p' ≤ k`, for
every `τ > 0`: after any prefix `l` and `N ≥ (1 + 66 · pfCpath · arbPsweep) log(2 k n log q / τ)` windows of a
`SweepSeq`, `D(Φρ‖E Φρ) ≤ τ`. -/
theorem secLe_ordinary_arb_logR (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {τ : ℝ} (hτ : 0 < τ) (l : List (Edge n))
    (S : SweepSeq n g) {N : ℕ}
    (hN : (1 + 66 * pfCpath q k Δ * arbPsweep q k g) *
      Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / τ) ≤ N) :
    SecLe n q p p' (l ++ S.list N) τ := by
  have hc : 0 ≤ 66 * pfCpath q k Δ * arbPsweep q k g :=
    mul_nonneg (mul_nonneg (by norm_num) (pfCpath_nonneg (by omega) hΔ)) arbPsweep_nonneg
  exact (secLe_of_winBound_log hq hk hn hpk hc le_rfl hτ (winBound_treeR hq hΔ hgap hn hs hpk) l S hN).mono
    (add_zero τ).le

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
  intro n q k g M S ε hn hq hk hε hε2 hgap hS
  exact weakGSweepLog_explicitR hgap (pathGapGe_pathGap q k) hn hq hk hε hε2 S hS

end StrongKDesign
