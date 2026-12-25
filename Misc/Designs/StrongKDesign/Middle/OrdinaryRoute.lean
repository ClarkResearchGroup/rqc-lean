import Misc.Designs.StrongKDesign.Brickwork.Middle.OrdinaryLog
import Designs.Strong.Additive.HigherMoments.Criteria.Ordinary
import Designs.Strong.Additive.HigherMoments.Criteria.WindowBounds
import Designs.KCopies.Step3RegionsToAll.Bisection

/-!
# Ordinary sectors for `g`-sweeps with one logarithm, routed comparison

The per-window bound comes from the path factorization `D(ρ‖Eρ) ≤ C_path · vEdgeSum` along a virtual order of a
spanning tree (`Drel_haarCE_le_pfCpath_vEdgeSum`). The virtual pairs are compared with the gates by routing
(`vEdgeSum_chanList_le_route`, `Designs/Strong/Additive/HigherMoments/Criteria/WindowBounds.lean`):
`vEdgeSum ≤ 66 · arbPsweep · (S(ρ') − S(ρ))`. The
tree comparison (`Misc/Designs/StrongKDesign/Middle/OrdinaryLog.lean`) has a rate larger by a factor of order `k log q/Δ`.

## Main results

* `winBound_treeR`: `WinBound n q g p p' (66 · pfCpath · arbPsweep) 0` in the ordinary sectors;
* `secLe_ordinary_arb_logR`: the ordinary sectors after `(1 + 66 · pfCpath · arbPsweep) log(2 k n log q / τ)` windows.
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

end StrongKDesign
