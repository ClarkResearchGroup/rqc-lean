import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Integrability and variance helpers on abstract measure spaces

* `Rqc.integrable_of_continuous`: a continuous real function on a compact space is integrable for every finite
  Borel measure (the survivor of the `ℝ`-valued copies; the `UG d`-specific copies are merged in a later wave);
* `Rqc.sq_integral_sub`: `E g² − (E g)² = E (g − E g)²` on a probability space.
-/

open MeasureTheory

namespace Rqc

/-- A continuous real function on a compact space is integrable with respect to every finite Borel measure.
(Statement kept exactly as the former `Walk.gs_integrable_of_continuous`; generalising the codomain to a normed
group is left to the wave that merges the `ℂ`-valued `UG d` copies.) -/
theorem integrable_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `E g² − (E g)² = E (g − E g)²` on a probability space -/
theorem sq_integral_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (h1 : Integrable g μ) (h2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ - (∫ x, g x ∂μ) ^ 2 := by
  set m := ∫ y, g y ∂μ
  have : ∀ x, (g x - m) ^ 2 = g x ^ 2 - (2 * m) * g x + m ^ 2 := fun x => by ring
  simp_rw [this]
  have h3 : Integrable (fun x => g x ^ 2 - (2 * m) * g x) μ := h2.sub (h1.const_mul _)
  rw [integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  ring

end Rqc
