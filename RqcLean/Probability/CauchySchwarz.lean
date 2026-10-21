import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cauchy–Schwarz for nonnegative functions with integrable squares

`Rqc.cauchy_schwarz_nonneg`: for nonnegative `f, g` with `f², g²` integrable, `f g` is integrable and
`∫ f g ≤ √(∫ f²) √(∫ g²)` (Mathlib's `integral_mul_le_Lp_mul_Lq_of_nonneg` at the conjugate exponents `(2, 2)`, stated
with integrable squares instead of `MemLp`).
-/

open MeasureTheory

namespace Rqc

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy–Schwarz for nonnegative functions with square-integrable squares -/
theorem cauchy_schwarz_nonneg (f g : Ω → ℝ) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) (hg2 : Integrable (fun ω => g ω ^ 2) μ) :
    Integrable (fun ω => f ω * g ω) μ
      ∧ ∫ ω, f ω * g ω ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm).2 hf2
  have hg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).2 hg2
  refine ⟨hf.integrable_mul hg, ?_⟩
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by rw [h2]; exact hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by rw [h2]; exact hg
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hf' hg'
  have e1 : ∫ ω, f ω ^ (2 : ℝ) ∂μ = ∫ ω, f ω ^ 2 ∂μ := by
    congr 1; funext ω; rw [Real.rpow_two]
  have e2 : ∫ ω, g ω ^ (2 : ℝ) ∂μ = ∫ ω, g ω ^ 2 ∂μ := by
    congr 1; funext ω; rw [Real.rpow_two]
  rw [e1, e2] at hHold
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

end Rqc
