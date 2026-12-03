import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Integrability and variance helpers on abstract measure spaces

* `Rqc.integrable_of_continuous`: a continuous function from a compact space to a normed group is integrable for
  every finite Borel measure (the single copy of the "continuous on a compact space is integrable" argument:
  it covers `haarU`, `haarU.prod haarU`, path measures `Measure.pi`, real and complex valued functions);
* `Rqc.sq_integral_sub`: `E g² − (E g)² = E (g − E g)²` on a probability space (the unnormalised form of
  `ProbabilityTheory.variance_def'`);
* `Rqc.abs_integral_sub_le`: `|E a − E b| ≤ c` on a probability space when `|a x − b x| ≤ c` for all `x`.
-/

open MeasureTheory

namespace Rqc

/-- A continuous function from a compact space to a normed group is integrable with respect to every
finite Borel measure. -/
theorem integrable_of_continuous {Y : Type*} {E : Type*} [NormedAddCommGroup E] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → E} (hf : Continuous f) : Integrable f μ :=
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

/-- `|E a − E b| ≤ c` when `|a x − b x| ≤ c` for all `x` (probability measure). -/
theorem abs_integral_sub_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {a b : X → ℝ} (ha : Integrable a ν) (hb : Integrable b ν) {c : ℝ} (h : ∀ x, |a x - b x| ≤ c) :
    |∫ x, a x ∂ν - ∫ x, b x ∂ν| ≤ c := by
  rw [← integral_sub ha hb]
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => a x - b x) (C := c)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa using this

end Rqc
