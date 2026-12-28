import Designs.Strong.Additive.HigherMoments.Sweeps.RepeatedSweep
import Misc.Designs.Architectures.Sweeps.HeadlineStatement

/-!
# One fixed sweep repeated, one `k`

* `periodicDesignFixedK : PeriodicDesignFixedK`, from `periodicDesign`
  (`Designs/Strong/Additive/HigherMoments/Sweeps/RepeatedSweep.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **`PeriodicDesignFixedK` holds.** -/
theorem periodicDesignFixedK : PeriodicDesignFixedK := by
  intro q Δ χ k hq hk
  obtain ⟨C, hC, H⟩ := periodicDesign q Δ χ hq
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlk : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  -- `log (2nk/ε) ≤ (1 + log (2k)) * (1 + log (n/ε))` and `log (n/ε) ≥ 1/2`
  set A := 1 + (k : ℝ) * Real.log (2 * k) * (1 + 2 * Real.log (2 * k)) with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (k : ℝ) * Real.log (2 * k) * (1 + 2 * Real.log (2 * k)) := by positivity
    linarith
  refine ⟨C * A, by positivity, ?_⟩
  intro n ε G _ B₀ R M S hn hε hε1 hconn hdeg hB hS hR
  refine (H k n ε G B₀ R M S hk hn hε hε1 hconn hdeg hB hS (le_trans ?_ hR)).isStrongDesign
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hlx : 1 / 2 ≤ Real.log (n / ε) := by
    have := Real.log_le_log (by norm_num) hx
    linarith only [this, Real.log_two_gt_d9]
  have hsplit : Real.log (2 * n * k / ε) = Real.log (2 * k) + Real.log (n / ε) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  have hmin : 0 ≤ min (boundarySum G) (sweepPhi q Δ G) := by
    refine le_min (boundarySum_nonneg G) ?_
    unfold sweepPhi
    split_ifs <;> positivity
  rw [mul_assoc C A]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [hsplit]
  have a := le_mul_of_one_le_left hmin hA1
  have b : (k : ℝ) * Real.log (2 * k) * (Real.log (2 * k) + Real.log (n / ε)) ≤
      (k : ℝ) * Real.log (2 * k) * ((1 + 2 * Real.log (2 * k)) * Real.log (n / ε)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hlx hlk
    linear_combination 2 * this
  have d : (k : ℝ) * Real.log (2 * k) * ((1 + 2 * Real.log (2 * k)) * Real.log (n / ε)) ≤ A * Real.log (n / ε) := by
    rw [hA]
    have e : (0 : ℝ) ≤ Real.log (n / ε) := by linarith
    linear_combination e
  linear_combination a + b + d

end StrongKDesign

end
