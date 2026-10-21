import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Chebyshev's inequality with a shift

If the mean of `S` is within `β` of a target value `L`, the variance is at most `V`, and `β < x`, then
`μ {x ≤ |S − L|} ≤ V / (x − β)²` (`Rqc.tail_le_of_mean_var`).  This is the form used for the concentration
statements of the entropy walk: the centred second moment is bounded by Markov's inequality applied to
`(S − E S)²`, and the distance between the mean and the target is absorbed into the threshold.
-/

open MeasureTheory

namespace Rqc

/-- **Shifted Chebyshev inequality.**  For an integrable square `(S − E S)²` on a finite measure space,
`|E S − L| ≤ β`, `E (S − E S)² ≤ V` and `β < x` give `μ {x ≤ |S − L|} ≤ V / (x − β)²`. -/
theorem tail_le_of_mean_var {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : Ω → ℝ} {L β V x : ℝ} (hint : Integrable (fun ω => (S ω - ∫ ω', S ω' ∂μ) ^ 2) μ)
    (hm : |∫ ω, S ω ∂μ - L| ≤ β) (hv : ∫ ω, (S ω - ∫ ω', S ω' ∂μ) ^ 2 ∂μ ≤ V) (hx : β < x) :
    (μ {ω | x ≤ |S ω - L|}).toReal ≤ V / (x - β) ^ 2 := by
  set m := ∫ ω, S ω ∂μ with hmdef
  have hpos : 0 < (x - β) ^ 2 := by
    have : 0 < x - β := by linarith
    positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg (S ω - m)) hint ((x - β) ^ 2)
  have hsub : {ω | x ≤ |S ω - L|} ⊆ {ω | (x - β) ^ 2 ≤ (S ω - m) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : |S ω - L| ≤ |S ω - m| + |m - L| := abs_sub_le _ _ _
    have h2 : x - β ≤ |S ω - m| := by linarith
    rw [← sq_abs (S ω - m)]
    exact pow_le_pow_left₀ (by linarith) h2 2
  have hmono : (μ {ω | x ≤ |S ω - L|}).toReal ≤ μ.real {ω | (x - β) ^ 2 ≤ (S ω - m) ^ 2} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [le_div_iff₀ hpos]
  calc (μ {ω | x ≤ |S ω - L|}).toReal * (x - β) ^ 2
      ≤ (x - β) ^ 2 * μ.real {ω | (x - β) ^ 2 ≤ (S ω - m) ^ 2} := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmono hpos.le
    _ ≤ ∫ ω, (S ω - m) ^ 2 ∂μ := hmk
    _ ≤ V := hv

end Rqc
