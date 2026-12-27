import Misc.Designs.Sharpenings.LabelChain.TotalVariation

/-!
# Total variation of the label chain from its return probabilities

The label chain of a random schedule `X` is reversible in the following sense: the chain of the reversed schedule is the
adjoint of the chain of `X` with respect to `π`. So the probability to return to `σ` after `X` and an independent reversed
copy of `X`, divided by its limit, is `1 + χ²`, with `χ²` the chi-square distance of the row `σ` of the kernel of `X`
from its limit. If this ratio is at most `1 + δ²`, the total variation distance is at most `δ`.

Hence a bound on the relative error of the chain gives a bound on its additive error at half the depth.

## Main results

* `sum_pos_sector_sub_le_of_return`: the statement for two adjoint kernels.
* `sum_labelKernel`: the rows of the averaged label chain sum to one.
* `sum_pos_sector_sub_labelKernel_le`: the statement for a random schedule.
-/

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n q : ℕ}

/-- **Total variation from return probabilities.** `K'` is the adjoint of the stochastic kernel `K` with respect to `π`, and
`K` preserves the parity. If `K * K'` returns to `σ` with probability at most `1 + δ²` times the limit, then the row `σ` of
`K` has total variation distance at most `δ` from the sector projection. -/
theorem sum_pos_sector_sub_le_of_return {r : ℝ} (hr : 1 < r) (K K' : Matrix (Config n) (Config n) ℝ)
    (hbal : ∀ x y, piWeight r x * K' x y = piWeight r y * K y x)
    (hpar : ∀ x y, parity x ≠ parity y → K x y = 0) (hsum : ∀ x, ∑ y, K x y = 1) {δ : ℝ} (hδ : 0 < δ)
    (σ : Config n) (h : (K * K') σ σ ≤ (1 + δ ^ 2) * sectorWeight r σ) :
    ∑ τ, max (sectorKernel r σ τ - K σ τ) 0 ≤ δ := by
  have hw : 0 < sectorWeight r σ := sectorWeight_pos hr σ
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c * sectorWeight r σ = 1 :=
    ⟨(sectorWeight r σ)⁻¹, inv_pos.2 hw, inv_mul_cancel₀ hw.ne'⟩
  -- the inequality for one entry
  have key : ∀ τ, 2 * δ * max (sectorKernel r σ τ - K σ τ) 0 ≤ δ ^ 2 * sectorKernel r σ τ +
      (c * (K σ τ * K' τ σ) - 2 * K σ τ + sectorKernel r σ τ) := by
    intro τ
    by_cases hp : parity σ = parity τ
    · have hw' : 0 < sectorWeight r τ := sectorWeight_pos hr τ
      have hb : sectorWeight r τ * K' τ σ = sectorWeight r σ * K σ τ := by
        unfold sectorWeight
        rw [hp, div_mul_eq_mul_div, div_mul_eq_mul_div, hbal τ σ]
      have hX : c * (K σ τ * K' τ σ) * sectorWeight r τ = K σ τ ^ 2 := by
        linear_combination c * K σ τ * hb + K σ τ ^ 2 * hc
      rw [sectorKernel, ite_eq_left hp]
      generalize c * (K σ τ * K' τ σ) = X at hX ⊢
      generalize K σ τ = k at hX ⊢
      generalize sectorWeight r τ = w at hw' hX ⊢
      have hY : (X - 2 * k + w) * w = (w - k) ^ 2 := by linear_combination hX
      rw [mul_max_of_nonneg _ _ (mul_pos two_pos hδ).le, mul_zero]
      refine max_le ?_ ?_
      · refine le_of_mul_le_mul_right ?_ hw'
        linarith only [hY, sq_nonneg (δ * w - (w - k))]
      · refine le_of_mul_le_mul_right ?_ hw'
        linarith only [hY, sq_nonneg (w - k), sq_nonneg (δ * w)]
    · rw [hpar σ τ hp, sectorKernel, ite_eq_right hp]
      simp
  -- the sum over the row
  have h1 : 2 * δ * ∑ τ, max (sectorKernel r σ τ - K σ τ) 0 ≤ δ ^ 2 * ∑ τ, sectorKernel r σ τ +
      (c * ∑ τ, K σ τ * K' τ σ - 2 * ∑ τ, K σ τ + ∑ τ, sectorKernel r σ τ) :=
    calc 2 * δ * ∑ τ, max (sectorKernel r σ τ - K σ τ) 0
        = ∑ τ, 2 * δ * max (sectorKernel r σ τ - K σ τ) 0 := Finset.mul_sum _ _ _
      _ ≤ ∑ τ, (δ ^ 2 * sectorKernel r σ τ +
            (c * (K σ τ * K' τ σ) - 2 * K σ τ + sectorKernel r σ τ)) := Finset.sum_le_sum fun τ _ => key τ
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
  rw [hsum σ, sum_sectorKernel hr] at h1
  rw [Matrix.mul_apply] at h
  have h2 := mul_le_mul_of_nonneg_left h hc0.le
  have h3 : c * ((1 + δ ^ 2) * sectorWeight r σ) = 1 + δ ^ 2 := by linear_combination (1 + δ ^ 2) * hc
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hδ)
  linarith only [h1, h2, h3]

/-- The rows of the averaged label chain sum to one. -/
theorem sum_labelKernel (hq : 2 ≤ q) (X : RandomSchedule n) (σ : Config n) : ∑ τ, labelKernel q X σ τ = 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  simp only [labelKernel_apply, ← X.mean_sum, sum_schedKernel hq', X.mean_const]

/-- **The label chain of a random schedule**: if the chain of `X` followed by an independent reversed copy of `X` returns to
`σ` with probability at most `1 + δ²` times the limit, the chain of `X` from `σ` is within total variation distance `δ` of
its limit. -/
theorem sum_pos_sector_sub_labelKernel_le (hq : 2 ≤ q) (X : RandomSchedule n) {δ : ℝ} (hδ : 0 < δ) (σ : Config n)
    (h : labelKernel q (X.append X.rev) σ σ ≤ (1 + δ ^ 2) * sectorWeight (q : ℝ) σ) :
    ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X σ τ) 0 ≤ δ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [labelKernel_append] at h
  exact sum_pos_sector_sub_le_of_return hq' (labelKernel q X) (labelKernel q X.rev) (labelKernel_balance X)
    (fun _ _ hp => labelKernel_parity hq X hp) (sum_labelKernel hq X) hδ σ h

end StrongDesign

end
