import Designs.KCopies.TwoHalves.Layout
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed
import Designs.Strong.Additive.HigherMoments.Sweeps.Statement
import Results.Strong.Additive.HigherMoments.Sweeps.AnyGraph

/-!
# Strong `k`-designs from strong 2-designs at accuracy `c ε⁴ / k⁶`

`SweepSharpDesign` (`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`) from the middle theorem with a seed
of constant accuracy. `DesignPoly.lean` has the version with seed accuracy `(ε / (2nk))^A`.

## Main results

* `sweepSharpDesign_of`: `MiddleSweepSeed → SweepSharpDesign`;
* **`sweepSharpDesign`**: `SweepSharpDesign`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `SweepSharpDesign` from the middle theorem with a seed of error `c θ² / k²`. -/
theorem sweepSharpDesign_of (hm : MiddleSweepSeed) : SweepSharpDesign := by
  intro q g hq hg
  obtain ⟨Cm, cm, hCm, hcm, H⟩ := hm q g hq hg
  refine ⟨10 * Cm, min cm 1 / 2500, by positivity, by positivity, ?_,
    fun k n ε G Pw R₂ R M S hk hn hε hε1 hconn hPw hK hS hR => ?_⟩
  · have := min_le_right cm (1 : ℝ)
    linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hθ := headlineTheta_pos (k := k) hε
  obtain ⟨N, hN, hmid⟩ :=
    H k n (headlineTheta ε k) G hk hn hθ (headlineTheta_le_half hε hε1) hconn
  set ε' := min cm 1 / 2500 * ε ^ 4 / (k : ℝ) ^ 6 with hε'
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ 1 := by
    have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
    have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have hc : min cm 1 / 2500 ≤ 1 := by
      have := min_le_right cm (1 : ℝ)
      linarith
    rw [hε', div_le_iff₀ (by positivity), one_mul]
    have hcε : min cm 1 / 2500 * ε ^ 4 ≤ 1 * 1 := mul_le_mul hc h4 (by positivity) zero_le_one
    linarith only [hcε, h6]
  have hη : ε' ≤ cm * headlineTheta ε k ^ 2 / (k : ℝ) ^ 2 := by
    have h25 : (2 * (k : ℝ) + 1) ^ 4 ≤ (5 / 2 * k) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hD : 64 * (2 * (k : ℝ) + 1) ^ 4 * k ^ 2 ≤ 2500 * k ^ 6 := by
      have := mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 64 * (k : ℝ) ^ 2)
      linear_combination this
    have hA : cm * headlineTheta ε k ^ 2 / (k : ℝ) ^ 2 = cm * ε ^ 4 / (64 * (2 * (k : ℝ) + 1) ^ 4 * k ^ 2) := by
      unfold headlineTheta
      field_simp
      ring
    have hB : ε' = min cm 1 * ε ^ 4 / (2500 * (k : ℝ) ^ 6) := by
      rw [hε']
      ring
    rw [hA, hB]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      (by positivity) hD
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S k ε).2 (sErrLe_of_middleWinAt (R := R) (N := N) hK
    (hmid.anti fun _ h => Tiled.mono h hPw) hε h0 h1 hη hS ?_)
  have hlog := headline_log hk hn hε hε1
  have hl2k := (headline_logs hk hn hε hε1).1
  have hNle : (N : ℝ) ≤ 5 * (Cm * k * Real.log (2 * k) * Real.log (2 * n * k / ε)) := by
    refine hN.trans ?_
    have := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (mul_nonneg hCm.le hk0.le) (zero_le_one.trans hl2k))
    linear_combination this
  have : (2 * (⌈R₂ ε'⌉₊ : ℝ) + 2 * N) ≤ R := by linarith only [hR, hNle]
  exact_mod_cast this

/-- **`SweepSharpDesign` holds.** -/
theorem sweepSharpDesign : SweepSharpDesign := sweepSharpDesign_of middleSweepSeed

end StrongKDesign

end
