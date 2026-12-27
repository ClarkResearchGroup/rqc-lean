import Designs.KCopies.TwoHalves.Layout
import Designs.Strong.Additive.HigherMoments.Sweeps.MiddleSeed
import Designs.Strong.Additive.HigherMoments.Sweeps.Statement
import Results.Strong.Additive.HigherMoments.Sweeps.AnyGraph

/-!
# Strong `k`-designs from strong 2-designs at accuracy `ε⁴ / (160000 k⁶)`

`SweepSharpDesign` (`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`) from the middle theorem with a seed
of constant accuracy. `DesignPoly.lean` has the version with seed accuracy `(ε / (2nk))^A`.

## Main results

* `sweepSharpDesign_of`: `MiddleSweepSeed → SweepSharpDesign`;
* **`sweepSharpDesign`**: `SweepSharpDesign`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem sweepC_pos {q g : ℕ} (hq : 1 ≤ q) (hg : 1 ≤ g) : 0 < sweepC q g := by
  have hq' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hg' : 0 ≤ Real.log g := Real.log_nonneg (by exact_mod_cast hg)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  unfold sweepC
  positivity

/-- `sweepC q g` grows by at least `10¹³` in each step of `g`. -/
theorem sweepC_add_le {q g : ℕ} (hq : 1 ≤ q) (hg : 1 ≤ g) : sweepC q g + 10 ^ 13 ≤ sweepC q (g + 1) := by
  have hl : 1 ≤ (1 + Real.log q) ^ 3 :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hq)))
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hG : 0 ≤ Real.log g := Real.log_nonneg hg1
  have hGG : Real.log g ≤ Real.log ((g + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith only [hg1]) (by push_cast; linarith only)
  have h1 : (g : ℝ) * (1 + Real.log g) + 1 ≤ ((g + 1 : ℕ) : ℝ) * (1 + Real.log ((g + 1 : ℕ) : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hGG) (Nat.cast_nonneg (g + 1))
    refine le_trans ?_ h
    push_cast
    linarith only [hG]
  have h0 : 0 ≤ (g : ℝ) * (1 + Real.log g) := by positivity
  have h2 := pow_le_pow_left₀ (by linarith only [h0]) h1 2
  have h3 : ((g : ℝ) * (1 + Real.log g)) ^ 2 + 1 ≤ (((g + 1 : ℕ) : ℝ) * (1 + Real.log ((g + 1 : ℕ) : ℝ))) ^ 2 := by
    linarith only [h2, h0]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * 10 ^ 13 * (1 + Real.log q) ^ 3 by positivity)
  unfold sweepC
  linarith only [h4, hl]

/-- `SweepSharpDesign` from the middle theorem with a seed of error `θ² / (64 k²)`. -/
theorem sweepSharpDesign_of (hm : MiddleSweepSeed) : SweepSharpDesign := by
  intro q g hq hg k n ε G Pw R₂ R M S hk hn hε hε1 hconn hPw hK hS hR
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hθ := headlineTheta_pos (k := k) hε
  obtain ⟨N, hN, hmid⟩ :=
    hm q g hq hg k n (headlineTheta ε k) G hk hn hθ (headlineTheta_le_half hε hε1) hconn
  set ε' := ε ^ 4 / (160000 * (k : ℝ) ^ 6) with hε'
  have h0 : 0 < ε' := by positivity
  have h1 : ε' ≤ 1 := by
    have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
    have h6 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    rw [hε', div_le_iff₀ (by positivity), one_mul]
    linarith only [h4, h6]
  have hη : ε' ≤ headlineTheta ε k ^ 2 / (64 * (k : ℝ) ^ 2) := by
    have h25 : (2 * (k : ℝ) + 1) ^ 4 ≤ (5 / 2 * k) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hD : 4096 * (2 * (k : ℝ) + 1) ^ 4 * k ^ 2 ≤ 160000 * k ^ 6 := by
      have := mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 4096 * (k : ℝ) ^ 2)
      linear_combination this
    have hA : headlineTheta ε k ^ 2 / (64 * (k : ℝ) ^ 2) = ε ^ 4 / (4096 * (2 * (k : ℝ) + 1) ^ 4 * k ^ 2) := by
      unfold headlineTheta
      field_simp
      ring
    rw [hA]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S k ε).2 (sErrLe_of_middleWinAt (R := R) (N := N) hK
    (hmid.anti fun _ h => Tiled.mono h hPw) hε h0 h1 hη hS ?_)
  have hlog := headline_log hk hn hε hε1
  have hl2k := (headline_logs hk hn hε hε1).1
  have hNle : (N : ℝ) ≤ sweepC q g / 2 * rowA k n ε := by
    refine hN.trans ?_
    have hC := (sweepC_pos (q := q) (by omega) hg).le
    have := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ sweepC q g / 10 * (k * Real.log (2 * k)) from
        mul_nonneg (by linarith only [hC]) (mul_nonneg hk0.le (zero_le_one.trans hl2k)))
    unfold rowA
    linear_combination this
  have : (2 * (⌈R₂ ε'⌉₊ : ℝ) + 2 * N) ≤ R := by linarith only [hR, hNle]
  exact_mod_cast this

/-- **`SweepSharpDesign` holds.** -/
theorem sweepSharpDesign : SweepSharpDesign := sweepSharpDesign_of middleSweepSeed

end StrongKDesign

end
