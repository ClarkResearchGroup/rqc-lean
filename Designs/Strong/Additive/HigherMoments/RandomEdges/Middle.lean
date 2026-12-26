import Designs.Model.MinCutDefsStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.NoGlobalPair
import Results.Definitions.Laws

/-!
# The accuracy of the blocks for a given target accuracy

The parallel error in every sector is at most the target accuracy `τ`, if it is at most `3 δ` for the blocks on inputs
without global pairs. Here `δ = mlDelAt τ k`.

## Main results

* `mlDelAt`, `mlDelAt_spec`, `log_mlDelAt_le`: the block accuracy `δ` with `36 (3 δ)^(1/2^(k/2)) = τ`, and
  `log (1/δ) ≤ mlMK k K · log (1/θ)` if `log (1/τ) ≤ K log (1/θ)`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ τ K : ℝ}

/-! ## The accuracy of the blocks -/

/-- The accuracy of the blocks for the target `τ`: `36 (3 δ)^(1/2^(k/2)) = τ`. -/
def mlDelAt (τ : ℝ) (k : ℕ) : ℝ := (τ / 36) ^ 2 ^ midJ k / 3

theorem mlMK_ge_one (k : ℕ) (hK : 0 ≤ K) : 1 ≤ mlMK k K := by
  have h : 0 ≤ (2 : ℝ) ^ midJ k * (4 + K) := by positivity
  unfold mlMK
  linarith

theorem mlDelAt_pos (hτ : 0 < τ) (k : ℕ) : 0 < mlDelAt τ k := by
  unfold mlDelAt
  positivity

theorem three_mlDelAt (τ : ℝ) (k : ℕ) : 3 * mlDelAt τ k = (τ / 36) ^ 2 ^ midJ k := by
  unfold mlDelAt
  ring

theorem mlDelAt_le (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (k : ℕ) : mlDelAt τ k ≤ 1 / 12 := by
  have h2 : (τ / 36) ^ 2 ^ midJ k ≤ τ / 36 :=
    pow_le_of_le_one (by positivity) (by linarith) (by positivity)
  unfold mlDelAt
  linarith

theorem mlDelAt_spec (hτ : 0 < τ) (k : ℕ) :
    36 * (3 * mlDelAt τ k) ^ ((1 / 2 : ℝ) ^ midJ k) = τ := by
  have h1 : 0 ≤ τ / 36 := by positivity
  have e : ((2 ^ midJ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ midJ k = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  rw [three_mlDelAt, ← Real.rpow_natCast, ← Real.rpow_mul h1, e, Real.rpow_one]
  ring

theorem log_mlDelAt_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hτ : 0 < τ) (hτK : Real.log (1 / τ) ≤ K * Real.log (1 / θ))
    (k : ℕ) : Real.log (1 / mlDelAt τ k) ≤ mlMK k K * Real.log (1 / θ) := by
  have h2 := ma_log_136_le hθ hθ4
  have h3 := ma_log_four_le hθ hθ4
  have h4 : Real.log 36 ≤ Real.log 136 := Real.log_le_log (by norm_num) (by norm_num)
  have h5 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have e : Real.log (1 / mlDelAt τ k) = 2 ^ midJ k * (Real.log 36 + Real.log (1 / τ)) + Real.log 3 := by
    unfold mlDelAt
    rw [one_div, Real.log_inv, Real.log_div (by positivity) (by norm_num), Real.log_pow,
      Real.log_div hτ.ne' (by norm_num), one_div, Real.log_inv]
    push_cast
    ring
  have h6 : Real.log 36 + Real.log (1 / τ) ≤ (4 + K) * Real.log (1 / θ) := by
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 ^ midJ k)
  rw [e]
  unfold mlMK
  linarith

end StrongKDesign

end
