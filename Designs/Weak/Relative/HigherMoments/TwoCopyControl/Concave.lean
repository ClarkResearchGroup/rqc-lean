import Mathlib.Analysis.MeanInequalities

/-!
# Sums of concave powers

`sum_mul_rpow_le`: for the exponent `21/25`, a sum `A₁ u^(21/25) + A₂ v^(21/25) + A₃ w^(21/25)` is at most
`D (a₁ u + a₂ v + a₃ w)^(21/25)`, if there are numbers `p₁ + p₂ + p₃ ≤ 1` with `Aᵢ^25 ≤ D^25 aᵢ^21 pᵢ^4`. These
conditions involve integer powers only. This is Hölder's inequality.
-/

noncomputable section

namespace StrongKDesign

/-- The 25th root of the condition `A^25 ≤ D^25 a^21 p^4`. -/
theorem le_mul_rpow_of_pow_le {A D a p : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h : A ^ 25 ≤ D ^ 25 * a ^ 21 * p ^ 4) : A ≤ D * a ^ (21 / 25 : ℝ) * p ^ (4 / 25 : ℝ) := by
  have e₁ : (a ^ (21 / 25 : ℝ)) ^ 25 = a ^ 21 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_natCast]
    norm_num
  have e₂ : (p ^ (4 / 25 : ℝ)) ^ 25 = p ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp, ← Real.rpow_natCast]
    norm_num
  refine (pow_le_pow_iff_left₀ hA (by positivity) (by norm_num : (25 : ℕ) ≠ 0)).mp (h.trans_eq ?_)
  rw [mul_pow, mul_pow, e₁, e₂]

/-- A term with `a u = 0` vanishes. -/
theorem mul_rpow_eq_zero_of_pow_le {A D a p u : ℝ} (hA : 0 ≤ A) (h : A ^ 25 ≤ D ^ 25 * a ^ 21 * p ^ 4)
    (h0 : a * u = 0) : A * u ^ (21 / 25 : ℝ) = 0 := by
  rcases mul_eq_zero.mp h0 with ha | hu
  · have h1 : A ^ 25 ≤ 0 := h.trans_eq (by rw [ha]; ring)
    have h2 : A = 0 := (pow_eq_zero_iff (by norm_num)).mp (le_antisymm h1 (pow_nonneg hA 25))
    rw [h2, zero_mul]
  · rw [hu, Real.zero_rpow (by norm_num), mul_zero]

/-- One term: `A u^(21/25) ≤ D S^(21/25) ((4/25) p + (21/25) a u / S)`. -/
theorem mul_rpow_le_of_pow_le {A D a p u S : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 ≤ a) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hS : 0 < S) (h : A ^ 25 ≤ D ^ 25 * a ^ 21 * p ^ 4) :
    A * u ^ (21 / 25 : ℝ) ≤ D * S ^ (21 / 25 : ℝ) * (4 / 25 * p + 21 / 25 * (a * u / S)) := by
  have h1 := mul_le_mul_of_nonneg_right (le_mul_rpow_of_pow_le hA hD ha hp h) (Real.rpow_nonneg hu (21 / 25))
  have hq : 0 ≤ a * u / S := by positivity
  have h2 : S ^ (21 / 25 : ℝ) * (a * u / S) ^ (21 / 25 : ℝ) = a ^ (21 / 25 : ℝ) * u ^ (21 / 25 : ℝ) := by
    have e : S * (a * u / S) = a * u := by field_simp
    rw [← Real.mul_rpow hS.le hq, e, Real.mul_rpow ha hu]
  have h3 : p ^ (4 / 25 : ℝ) * (a * u / S) ^ (21 / 25 : ℝ) ≤ 4 / 25 * p + 21 / 25 * (a * u / S) :=
    Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num) hp hq (by norm_num)
  calc A * u ^ (21 / 25 : ℝ)
      ≤ D * a ^ (21 / 25 : ℝ) * p ^ (4 / 25 : ℝ) * u ^ (21 / 25 : ℝ) := h1
    _ = D * p ^ (4 / 25 : ℝ) * (a ^ (21 / 25 : ℝ) * u ^ (21 / 25 : ℝ)) := by ring
    _ = D * S ^ (21 / 25 : ℝ) * (p ^ (4 / 25 : ℝ) * (a * u / S) ^ (21 / 25 : ℝ)) := by rw [← h2]; ring
    _ ≤ D * S ^ (21 / 25 : ℝ) * (4 / 25 * p + 21 / 25 * (a * u / S)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Hölder's inequality for three terms**, with the exponent `21/25`. -/
theorem sum_mul_rpow_le {A₁ A₂ A₃ D a₁ a₂ a₃ p₁ p₂ p₃ u v w : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hD : 0 ≤ D) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h₁ : A₁ ^ 25 ≤ D ^ 25 * a₁ ^ 21 * p₁ ^ 4)
    (h₂ : A₂ ^ 25 ≤ D ^ 25 * a₂ ^ 21 * p₂ ^ 4) (h₃ : A₃ ^ 25 ≤ D ^ 25 * a₃ ^ 21 * p₃ ^ 4) (hp : p₁ + p₂ + p₃ ≤ 1) :
    A₁ * u ^ (21 / 25 : ℝ) + A₂ * v ^ (21 / 25 : ℝ) + A₃ * w ^ (21 / 25 : ℝ) ≤
      D * (a₁ * u + a₂ * v + a₃ * w) ^ (21 / 25 : ℝ) := by
  have n₁ : 0 ≤ a₁ * u := mul_nonneg ha₁ hu
  have n₂ : 0 ≤ a₂ * v := mul_nonneg ha₂ hv
  have n₃ : 0 ≤ a₃ * w := mul_nonneg ha₃ hw
  obtain ⟨S, hS⟩ : ∃ S, S = a₁ * u + a₂ * v + a₃ * w := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [mul_rpow_eq_zero_of_pow_le hA₁ h₁ (by linarith only [n₁, n₂, n₃, hS, h0]),
      mul_rpow_eq_zero_of_pow_le hA₂ h₂ (by linarith only [n₁, n₂, n₃, hS, h0]),
      mul_rpow_eq_zero_of_pow_le hA₃ h₃ (by linarith only [n₁, n₂, n₃, hS, h0]), add_zero, add_zero]
    positivity
  · have hsum : a₁ * u / S + a₂ * v / S + a₃ * w / S = 1 := by
      rw [← add_div, ← add_div, ← hS, div_self h0.ne']
    calc A₁ * u ^ (21 / 25 : ℝ) + A₂ * v ^ (21 / 25 : ℝ) + A₃ * w ^ (21 / 25 : ℝ)
        ≤ D * S ^ (21 / 25 : ℝ) * (4 / 25 * p₁ + 21 / 25 * (a₁ * u / S)) +
            D * S ^ (21 / 25 : ℝ) * (4 / 25 * p₂ + 21 / 25 * (a₂ * v / S)) +
            D * S ^ (21 / 25 : ℝ) * (4 / 25 * p₃ + 21 / 25 * (a₃ * w / S)) :=
          add_le_add (add_le_add (mul_rpow_le_of_pow_le hA₁ hD ha₁ hp₁ hu h0 h₁)
            (mul_rpow_le_of_pow_le hA₂ hD ha₂ hp₂ hv h0 h₂)) (mul_rpow_le_of_pow_le hA₃ hD ha₃ hp₃ hw h0 h₃)
      _ = D * S ^ (21 / 25 : ℝ) * (4 / 25 * (p₁ + p₂ + p₃) +
            21 / 25 * (a₁ * u / S + a₂ * v / S + a₃ * w / S)) := by ring
      _ ≤ D * S ^ (21 / 25 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (by rw [hsum]; linarith only [hp]) (by positivity)
      _ = D * S ^ (21 / 25 : ℝ) := mul_one _

end StrongKDesign

end
