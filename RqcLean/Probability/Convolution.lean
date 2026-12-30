import Mathlib

/-!
# Convolution of measures on a group

`μ ∗ₘ ν` is the law of `x y` for independent `x` from `μ` and `y` from `ν` (`MeasureTheory.Measure.mconv`).

* `map_prod_mul`: the law of `a x * b y` for independent `x` and `y`.
* `map_inv_mconv`: inversion reverses the order of a convolution.
* `sum_smul_mconv_sum_smul`: convolution is bilinear, for finite weighted sums.
* `map_sum_smul`: the image of a finite weighted sum of measures.
-/

open MeasureTheory
open scoped ENNReal

namespace Rqc

/-- The image of a finite weighted sum is the weighted sum of the images. -/
theorem map_sum_smul {α β I : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype I] {f : α → β}
    (hf : Measurable f) (a : I → ℝ≥0∞) (μ : I → Measure α) :
    (∑ i, a i • μ i).map f = ∑ i, a i • (μ i).map f := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  simp only [lintegral_map hg hf, lintegral_finsetSum_measure, lintegral_smul_measure]

variable {G : Type*} [MeasurableSpace G]

/-- The convolution of two finite weighted sums. -/
theorem sum_smul_mconv_sum_smul [Monoid G] [MeasurableMul₂ G] {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ≥0∞) (μ : I → Measure G) (b : J → ℝ≥0∞) (ν : J → Measure G) [∀ j, SFinite (ν j)]
    [SFinite (∑ j, b j • ν j)] :
    (∑ i, a i • μ i) ∗ₘ (∑ j, b j • ν j) = ∑ i, ∑ j, (a i * b j) • (μ i ∗ₘ ν j) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun p : G × G => f (p.1 * p.2) := hf.comp measurable_mul
  rw [Measure.lintegral_mconv hf]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, Measure.lintegral_mconv hf, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum' _ fun j _ => (hf'.lintegral_prod_right'.const_mul _).aemeasurable, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ hf'.lintegral_prod_right', mul_assoc]

/-- The law of `a x * b y`, for independent `x` from `μ` and `y` from `ν`, is the convolution of the laws of `a x` and
`b y`. -/
theorem map_prod_mul [Monoid G] [MeasurableMul₂ G] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {a : α → G} {b : β → G} (ha : Measurable a)
    (hb : Measurable b) : (μ.prod ν).map (fun p => a p.1 * b p.2) = μ.map a ∗ₘ ν.map b := by
  rw [Measure.mconv, Measure.map_prod_map _ _ ha hb, Measure.map_map measurable_mul (ha.prodMap hb)]
  rfl

/-- The law of `(x y)⁻¹ = y⁻¹ x⁻¹`. -/
theorem map_inv_mconv [Group G] [MeasurableMul₂ G] [MeasurableInv G] (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ ∗ₘ ν).map (·⁻¹) = ν.map (·⁻¹) ∗ₘ μ.map (·⁻¹) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h2 : Measurable fun p : G × G => f (p.1 * p.2) := hf.comp measurable_mul
  have h3 : Measurable fun x : G => f x⁻¹ := hf.comp measurable_inv
  have h1 : Measurable fun p : G × G => f (p.2⁻¹ * p.1⁻¹) :=
    hf.comp (measurable_snd.inv.mul measurable_fst.inv)
  rw [lintegral_map hf measurable_inv, Measure.lintegral_mconv h3, Measure.lintegral_mconv hf,
    lintegral_map h2.lintegral_prod_right' measurable_inv]
  simp only [mul_inv_rev]
  rw [lintegral_lintegral_swap h1.aemeasurable]
  refine lintegral_congr fun y => ?_
  have h4 : Measurable fun x : G => f (y⁻¹ * x) := hf.comp (measurable_const_mul _)
  exact (lintegral_map h4 measurable_inv).symm

end Rqc
