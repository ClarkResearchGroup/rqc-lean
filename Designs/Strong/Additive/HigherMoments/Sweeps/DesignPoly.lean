import Designs.KCopies.TwoHalves.Layout
import Designs.Strong.Additive.HigherMoments.Sweeps.Middle
import Designs.Strong.Additive.HigherMoments.Sweeps.Statement

/-!
# Strong `k`-designs from consecutive sweeps: the version with an accurate seed

Proof of `SweepSharpDesignPoly` (`Statement.lean`) from `MiddleSweepSharp`.

## Main results

* `sweepSharpDesignPoly_of`: `MiddleSweepSharp → SweepSharpDesignPoly`;
* **`sweepSharpDesignPoly`**: `SweepSharpDesignPoly`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `SweepSharpDesignPoly` from the middle theorem with a seed of error polynomial in `θ / (nk)`. -/
theorem sweepSharpDesignPoly_of (hm : MiddleSweepSharp) : SweepSharpDesignPoly := by
  intro q g hq hg
  obtain ⟨Cm, hCm, H⟩ := hm q g hq hg
  refine ⟨10 * Cm, 5 * Cm, by positivity, by positivity,
    fun k n ε G Pw R₂ R M S hk hn hε hε1 hconn hPw hK hS hR => ?_⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ := headlineTheta_pos (k := k) hε
  obtain ⟨N, η, hN, hη0, hηlog, hmid⟩ :=
    H k n (headlineTheta ε k) G hk hn hθ (headlineTheta_le_half hε hε1) hconn
  set ε' := (ε / (2 * n * k)) ^ (5 * Cm) with hε'
  have hbase : 0 < ε / (2 * n * k) := by positivity
  have h0 : 0 < ε' := Real.rpow_pos_of_pos hbase _
  have h1 : ε' ≤ 1 := by
    refine Real.rpow_le_one hbase.le ?_ (by positivity)
    rw [div_le_one (by positivity)]
    have := mul_le_mul hn2 hk2 (by norm_num) hn0.le
    linarith only [this, hε1]
  have hlog := headline_log hk hn hε hε1
  have hη : ε' ≤ η := by
    rw [← Real.log_le_log_iff h0 hη0, hε', Real.log_rpow hbase,
      show ε / (2 * n * k) = (2 * n * k / ε)⁻¹ by rw [inv_div], Real.log_inv]
    rw [one_div, Real.log_inv] at hηlog
    have := mul_le_mul_of_nonneg_left hlog hCm.le
    linarith only [this, hηlog]
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S k ε).2 (sErrLe_of_middleWinAt (R := R) (N := N) hK
    (hmid.anti fun _ h => Tiled.mono h hPw) hε h0 h1 hη hS ?_)
  have hl2k := (headline_logs hk hn hε hε1).1
  have hNle : (N : ℝ) ≤ 5 * (Cm * k * Real.log (2 * k) * Real.log (2 * n * k / ε)) := by
    refine hN.trans ?_
    have := mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (mul_nonneg hCm.le hk0.le) (zero_le_one.trans hl2k))
    linear_combination this
  have : (2 * (⌈R₂ ε'⌉₊ : ℝ) + 2 * N) ≤ R := by linarith only [hR, hNle]
  exact_mod_cast this

/-- **`SweepSharpDesignPoly` holds.** -/
theorem sweepSharpDesignPoly : SweepSharpDesignPoly := sweepSharpDesignPoly_of middleSweepSharp

end StrongKDesign

end
