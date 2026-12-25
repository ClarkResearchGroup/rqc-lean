import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.Architectures
import Misc.Designs.Architectures.Sweeps.ChosenRowsStatement

/-!
# Table rows for designed schedules, one `k`

`chosenRowTreeFixedK`, `chosenRowExpanderFixedK`, `chosenRowCompleteFixedK`, from the theorems without the suffix
(`Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/Architectures.lean`) and `chosenRow_fixedK`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

/-- For one `k`, `k log (2 n k / ε)` is at most a constant times `log (n / ε)`. -/
theorem chosenRow_fixedK {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (k : ℝ) * Real.log (2 * n * k / ε) ≤
        (k * (1 + 2 * Real.log (2 * k))) * Real.log ((n : ℝ) / ε) ∧
      0 ≤ Real.log ((n : ℝ) / ε) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlX : 1 / 2 ≤ Real.log ((n : ℝ) / ε) :=
    le_trans (by linarith only [Real.log_two_gt_d9]) (Real.log_le_log two_pos hX)
  have hl2k : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have e : Real.log (2 * n * k / ε) = Real.log ((n : ℝ) / ε) + Real.log (2 * k) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨?_, by linarith⟩
  rw [e, mul_assoc (k : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := mul_le_mul_of_nonneg_left hlX hl2k
  linear_combination 2 * this

/-- **`ChosenRowTreeFixedK` holds.** -/
theorem chosenRowTreeFixedK : ChosenRowTreeFixedK := by
  intro q Δ k hq hk
  obtain ⟨C, hC, H'⟩ := chosenRowTree q Δ hq
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set K : ℝ := k * (1 + 2 * Real.log (2 * k)) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨C * K, mul_pos hC (by linarith), fun n H G _ r hn hconn hdeg hr ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ :=
    H' k n H G r hk hn hconn hdeg hr ε hε hε1
  refine ⟨L, R, S, hS, hadj, hR.trans ?_, herr⟩
  have h := (chosenRow_fixedK hk hn hε hε1).1
  refine (mul_le_mul_of_nonneg_left (show _ ≤ K * ((H : ℝ) + Real.log ((n : ℝ) / ε)) from ?_) hC.le).trans_eq
    (by ring)
  have := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) H) hK1
  linear_combination h + this

/-- **`ChosenRowExpanderFixedK` holds.** -/
theorem chosenRowExpanderFixedK : ChosenRowExpanderFixedK := by
  intro q Δ k h hq hk hh
  obtain ⟨C, hC, H'⟩ := chosenRowExpander q Δ h hq hh
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  refine ⟨C * (k * (1 + 2 * Real.log (2 * k))), by positivity,
    fun n G _ hn hconn hdeg hexp ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hadj, hR, herr⟩ :=
    H' k n G hk hn hconn hdeg hexp ε hε hε1
  refine ⟨L, R, S, hS, hadj, hR.trans ?_, herr⟩
  exact (mul_le_mul_of_nonneg_left (chosenRow_fixedK hk hn hε hε1).1 hC.le).trans_eq (by ring)

/-- **`ChosenRowCompleteFixedK` holds.** -/
theorem chosenRowCompleteFixedK : ChosenRowCompleteFixedK := by
  intro q k hq hk
  obtain ⟨C, hC, H'⟩ := chosenRowComplete q hq
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  refine ⟨C * (k * (1 + 2 * Real.log (2 * k))), by positivity, fun n hn ε hε hε1 => ?_⟩
  obtain ⟨L, R, S, hS, hR, herr⟩ := H' k n hk hn ε hε hε1
  refine ⟨L, R, S, hS, hR.trans ?_, herr⟩
  exact (mul_le_mul_of_nonneg_left (chosenRow_fixedK hk hn hε hε1).1 hC.le).trans_eq (by ring)

end Chosen

end StrongKDesign

end
