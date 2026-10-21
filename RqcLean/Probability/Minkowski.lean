import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Minkowski's inequality for finite sums in `L²`, in integral form

`Rqc.integral_le_sq_sum_of_integral_sq_le`: if `0 ≤ F ≤ (Σᵢ yᵢ)²` pointwise and `∫ yᵢ² ≤ τᵢ²` with `τᵢ ≥ 0`,
then `∫ F ≤ (Σᵢ τᵢ)²`.  (The proof weights the Cauchy–Schwarz inequality
`(Σ yᵢ)² ≤ (Σ wᵢ) Σ yᵢ²/wᵢ` with `wᵢ = τᵢ + η` and lets `η → 0`.)
-/

open MeasureTheory

namespace Rqc

/-- **Minkowski in `L²(μ)` for a finite family** (integral form). -/
theorem integral_le_sq_sum_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*}
    (s : Finset ι)
    (y : ι → Ω → ℝ) (τ : ι → ℝ)
    (hτ : ∀ i ∈ s, 0 ≤ τ i)
    (hint : ∀ i ∈ s, Integrable (fun U => y i U ^ 2) μ)
    (hE : ∀ i ∈ s, ∫ U, y i U ^ 2 ∂μ ≤ τ i ^ 2)
    (F : Ω → ℝ) (hF0 : ∀ U, 0 ≤ F U) (hF : ∀ U, F U ≤ (∑ i ∈ s, y i U) ^ 2) :
    ∫ U, F U ∂μ ≤ (∑ i ∈ s, τ i) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have : ∀ U, F U ≤ 0 := fun U => by simpa using hF U
    simpa using integral_nonpos (μ := μ) (f := F) this
  set S := ∑ i ∈ s, τ i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg hτ
  set n : ℝ := (s.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have key : ∀ η : ℝ, 0 < η → ∫ U, F U ∂μ ≤ (S + n * η) * S := by
    intro η hη
    have hw : ∀ i ∈ s, 0 < τ i + η := fun i hi => by linarith [hτ i hi]
    set W := ∑ i ∈ s, (τ i + η) with hW
    have hW0 : 0 < W := Finset.sum_pos hw hs
    have hWe : W = S + n * η := by
      simp [hW, hS, hn, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hpt : ∀ U, F U ≤ W * ∑ i ∈ s, y i U ^ 2 / (τ i + η) := by
      intro U
      have h := Finset.sq_sum_div_le_sum_sq_div s (fun i => y i U) hw
      rw [div_le_iff₀ hW0] at h
      calc F U ≤ _ := hF U
        _ ≤ _ := by rw [mul_comm]; exact h
    have hI : Integrable (fun U => W * ∑ i ∈ s, y i U ^ 2 / (τ i + η)) μ := by
      refine Integrable.const_mul (integrable_finsetSum _ fun i hi => ?_) _
      exact (hint i hi).div_const _
    calc ∫ U, F U ∂μ ≤ ∫ U, W * ∑ i ∈ s, y i U ^ 2 / (τ i + η) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hI
            (Filter.Eventually.of_forall hpt)
      _ = W * ∑ i ∈ s, (∫ U, y i U ^ 2 ∂μ) / (τ i + η) := by
          rw [integral_const_mul, integral_finsetSum _ fun i hi => (hint i hi).div_const _]
          simp_rw [integral_div]
      _ ≤ W * S := by
          refine mul_le_mul_of_nonneg_left ?_ hW0.le
          refine Finset.sum_le_sum fun i hi => ?_
          rw [div_le_iff₀ (hw i hi)]
          have := hE i hi
          nlinarith [hτ i hi]
      _ = (S + n * η) * S := by rw [hWe]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < n * S + 1 := by positivity
  have := key (ε / (n * S + 1)) (by positivity)
  refine this.trans ?_
  have e : (S + n * (ε / (n * S + 1))) * S = S ^ 2 + ε * ((n * S) / (n * S + 1)) := by
    field_simp
  rw [e]
  have : (n * S) / (n * S + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
  nlinarith

end Rqc
