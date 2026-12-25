import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog
import Misc.Designs.StrongKDesign.Middle.SweepBrickwork
import Misc.Designs.StrongKDesign.Tools.SweepProductionJS

/-!
# Ordinary sectors for `g`-sweeps without an additive gluing term, tree comparison

Split from `Misc/Designs/StrongKDesign/Middle/OrdinaryLog.lean`. In the ordinary sectors `p = 0 ∨ p' = 0`, `p + p' ≤ k`,
the tree factorization `Drel_haarCE_le_tree` (`Designs/KCopies/Step3RegionsToAll/Bisection.lean`) and the entropy
produced by a
sweep
(Eisert Lemma 4.2, `sum_Drel_gateSweep_le_vnEntropy`) give a relaxation step `x_{s+1} ≤ c (x_s − x_{s+1})` with rate
`c = 3 arbK4 q k Δ · pfCpath q k Δ · arbPsweep q k g` for `g`-sweeps, so one logarithm of `n/τ` windows. The routed
form (`secLe_ordinary_arb_logR`, `Misc/Designs/StrongKDesign/Middle/OrdinaryRoute.lean`) has the rate
`66 · pfCpath · arbPsweep`, smaller by a factor of order `k log q/Δ`.

## Main results

* `winBound_tree`: `WinBound n q g p p' (3 arbK4 · pfCpath · arbPsweep) 0` in the ordinary sectors;
* `secLe_ordinary_arb_log`: after any prefix and `N ≥ (1 + 3 arbK4 · pfCpath · arbPsweep) log(2 k n log q / τ)`
  windows of a `SweepSeq`, `D(Φρ‖EΦρ) ≤ τ`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## `g`-sweeps -/

section Window

variable {n q k g : ℕ} {Δ : ℝ}

/-- **Per-window bound with no additive term, ordinary sectors.** After every `g`-sweep `B` of `n ≥ 2` sites,
`D(ρ'‖Eρ') ≤ 3 arbK4 · pfCpath · arbPsweep · (S(ρ') − S(ρ))`, `ρ' = chanList B ρ`: the tree factorization
`Drel_haarCE_le_tree` at `ρ'`, then Lemma 4.2 for the gates of `B`. -/
theorem winBound_tree (hq : 2 ≤ q) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n) {p p' : ℕ}
    (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) :
    WinBound n q g p p' (3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g) 0 := fun B hB α _ _ ρ hρ htr => by
  have hρ' := posDef_chanList p p' α B hρ
  have htr' : (chanList p p' α B ρ).trace.re = 1 := by rw [trace_chanList]; exact htr
  have h1 := Drel_haarCE_le_tree p p' α hq hΔ hgap hs hpk hn hB.1 hρ' htr'
  have h2 := sum_Drel_gateSweep_le_vnEntropy p p' α (show 1 ≤ q by omega) hpk hB hρ htr
  have hP : sweepConstJSLog g ((q : ℝ) ^ (4 * k)) = arbPsweep q k g := sweepConstJSLog_pow g q k
  have hsum : ∑ i ∈ Finset.range B.length,
        Rqc.Drel (chanList p p' α B ρ) (gateSeq p p' α B i (chanList p p' α B ρ)) =
      ∑ i : Fin B.length, Rqc.Drel (chanList p p' α B ρ) (gateCE p p' α B[i] (chanList p p' α B ρ)) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [gateSeq_of_lt p p' α i.2]; rfl
  rw [hsum, hP] at h2
  have hC : 0 ≤ 3 * arbK4 q k Δ * pfCpath q k Δ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four (by omega) hΔ)))
      (pfCpath_nonneg (by omega) hΔ)
  rw [add_zero]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq ?_))
  ring

/-- **Ordinary sector for `g`-sweeps, one logarithm.** Given `PathGapGe q k Δ`, `Δ > 0`, in the sectors
`p = 0 ∨ p' = 0`, `p + p' ≤ k`, for every `τ > 0`: after any prefix `l` and
`N ≥ (1 + 3 arbK4 · pfCpath · arbPsweep) log(2 k n log q / τ)` windows of a `SweepSeq`, `D(Φρ‖E Φρ) ≤ τ`. -/
theorem secLe_ordinary_arb_log (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    {p p' : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k) {τ : ℝ} (hτ : 0 < τ) (l : List (Edge n))
    (S : SweepSeq n g) {N : ℕ}
    (hN : (1 + 3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g) *
      Real.log (2 * (k : ℝ) * (n : ℝ) * Real.log q / τ) ≤ N) :
    SecLe n q p p' (l ++ S.list N) τ := by
  have hc : 0 ≤ 3 * arbK4 q k Δ * pfCpath q k Δ * arbPsweep q k g :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) (arbK4_ge_four (by omega) hΔ)))
      (pfCpath_nonneg (by omega) hΔ)) arbPsweep_nonneg
  exact (secLe_of_winBound_log hq hk hn hpk hc le_rfl hτ (winBound_tree hq hΔ hgap hn hs hpk) l S hN).mono
    (add_zero τ).le

end Window

end StrongKDesign
