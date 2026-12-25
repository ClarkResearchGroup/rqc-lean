import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.Operational.Strong
import Designs.Graphs.Staircase
import Misc.Designs.StrongKDesign.Rows.Statement

/-!
# Strong `k`-designs: the expander row

The `k = 2` input of the expander row for `arbWindowsK` (`Misc/Designs/StrongKDesign/NoOS.lean`) with the window type
`ExpanderSweep n g h` (a `g`-sweep with wall-cost expansion `h`): the block criterion `wallBlocks` with wall function
`max 1 (h s)`. The row statement itself (`expanderRowK`) is in `Misc/Designs/StrongKDesign/Rows/Proof.lean`.

## Main results

* `expanderR₂_nonneg`: `expanderR₂ n q h ε ≥ 0` for `n ≥ 1`, `h ≥ 0`, `0 < ε ≤ 1`.
* `sigmaF_expansion_le`: `∑_{s ≤ n/2} 1/max 1 (h s) ≤ (1 + log n)/h`.
* `k2Windows_expander`: `K2Windows n q (ExpanderSweep n g h) (expanderR₂ n q h)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem expanderR₂_nonneg {n q : ℕ} {h ε : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ expanderR₂ n q h ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ Real.log (2 * n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith only [hn', hε1])
  have h2 : 0 ≤ Real.log n := Real.log_nonneg hn'
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  unfold expanderR₂
  positivity

theorem sigmaF_expansion_le {n : ℕ} {h : ℝ} (hn : 2 ≤ n) (h0 : 0 < h) :
    sigmaF n (fun s => max 1 (h * s)) ≤ (1 + Real.log n) / h := by
  have hle : sigmaF n (fun s => max 1 (h * s)) ≤ (∑ s ∈ Finset.Icc 1 (n / 2), ((s : ℝ))⁻¹) / h := by
    rw [sigmaF, Finset.sum_div]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs' : (0 : ℝ) < s := by exact_mod_cast (Finset.mem_Icc.1 hs).1
    rw [div_eq_mul_inv ((s : ℝ))⁻¹, ← mul_inv, mul_comm (s : ℝ), ← one_div]
    exact one_div_le_one_div_of_le (mul_pos h0 hs') (le_max_right _ _)
  refine hle.trans (div_le_div_of_nonneg_right ?_ h0.le)
  have hh := harmonic_le_one_add_log (n / 2)
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hm : (0 : ℝ) < (n / 2 : ℕ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hmn : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  linarith only [hh, Real.log_le_log hm hmn]

theorem k2Windows_expander {n q g : ℕ} {h : ℝ} (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : 0 < h) (_h1 : h ≤ 1) :
    K2Windows n q (ExpanderSweep n g h) (expanderR₂ n q h) := by
  intro ε' hε0 hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have hf : AdmissibleF n fun s => max 1 (h * s) :=
    ⟨fun _ _ _ => le_max_left _ _, fun _ _ _ hst _ =>
      max_le_max le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hst) h0.le)⟩
  have hcount : 16 * sigmaF n (fun s => max 1 (h * s)) + 18 * Real.log (2 * n / ε') ≤ Real.log 2 * R := by
    unfold expanderR₂ at hR
    rw [div_le_iff₀' (Real.log_pos one_lt_two)] at hR
    linarith only [hR, sigmaF_expansion_le hn h0]
  have hm : MeasErrLe (q := q) S ε' := by
    refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
    refine FixedSchedule.advantage_le_of_windows hq hn S _ hf hε0 hε1
      (StrongDesign.hasWindows_mono (fun B hB A hA => ?_) hS) hcount Q₁ Q₂ x
    have h2 := hB.2 A hA
    have hs : 1 ≤ min A.card (n - A.card) := by
      have := not_absorbed_card hA
      omega
    have h3 : 0 < wallCost B A := by
      have : (0 : ℝ) < wallCost B A := lt_of_lt_of_le (mul_pos h0 (by exact_mod_cast hs)) h2
      exact_mod_cast this
    exact max_le (by exact_mod_cast h3) h2
  exact (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 ε').2 (sErrLe_two_of_measErrLe hm)

end StrongKDesign
