import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeDirection
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.SameDirection
import Designs.Operational.TwoQuery
import Designs.Operational.Strong

/-!
# Strong 2-designs from random perfect matchings

`twoDesignPerfectMatchings`: for even `n ≥ 10`, `T ≥ (2 log n + log (2/ε)) / log (1/ρ)` random perfect matching layers
with `ρ = matchingRate q` form a strong `ε`-approximate 2-design. Two queries in the same direction have advantage at most
`(n - 1) ρ^T` (`matchingSameDirection`), two in opposite directions at most `2 (n - 1)² ρ^T`
(`matchingOppositeDirection`).
-/

noncomputable section

namespace StrongDesign

open Real StrongKDesign

theorem matchingRate_lt_one {q : ℕ} (hq : 2 ≤ q) : matchingRate q < 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h : oneSiteProb q ≤ 2 / 5 := by
    unfold oneSiteProb
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hq']
  rw [← rate_oneSiteProb]
  unfold LayerGates.rate
  linarith only [h, sq_nonneg (oneSiteProb q)]

/-- **Random perfect matchings.** -/
theorem twoDesignPerfectMatchings : TwoDesignPerfectMatchings := by
  intro n q _ ε T hq hn hn10 hε hε1 hT
  have hρ0 := matchingRate_pos hq
  have hρ1 := matchingRate_lt_one hq
  set ρ := matchingRate q
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hL : 0 < log (1 / ρ) := log_pos (by rw [lt_div_iff₀ hρ0, one_mul]; exact hρ1)
  have hN : 0 < 2 * log n + log (2 / ε) := by
    have h1 : 0 < log (n : ℝ) := log_pos (by linarith only [hn'])
    have h2 : 0 < log (2 / ε) := log_pos (by rw [lt_div_iff₀ hε]; linarith only [hε1])
    linarith only [h1, h2]
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with rfl | h
    · rw [Nat.cast_zero] at hT
      exact absurd hT (not_le.2 (div_pos hN hL))
    · exact h
  rw [div_le_iff₀ hL] at hT
  have hpow : ρ ^ T ≤ ε / (2 * (n : ℝ) ^ 2) := by
    rw [← log_le_log_iff (pow_pos hρ0 T) (by positivity), log_pow, log_div hε.ne' (by positivity),
      log_mul two_ne_zero (by positivity), log_pow]
    rw [log_div two_ne_zero hε.ne', one_div, log_inv] at hT
    push_cast
    linarith only [hT]
  have hbound : 2 * ((n : ℝ) - 1) ^ 2 * ρ ^ T ≤ ε := by
    have h1 : ((n : ℝ) - 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn']
    calc 2 * ((n : ℝ) - 1) ^ 2 * ρ ^ T ≤ 2 * (n : ℝ) ^ 2 * (ε / (2 * (n : ℝ) ^ 2)) :=
          mul_le_mul (by linarith only [h1]) hpow (pow_nonneg hρ0.le T) (by positivity)
      _ = ε := by field_simp
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff (matchingSchedule n T) 2 ε).2 ?_
  refine sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · have h1 : (n : ℝ) - 1 ≤ 2 * ((n : ℝ) - 1) ^ 2 := by nlinarith only [hn']
    exact (matchingSameDirection n q T hq hn (by omega) Q₁ Q₂ hQ α x).trans
      ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ0.le T)).trans hbound)
  · exact (matchingOppositeDirection n q T hq hn hn10 hT1 Q₁ Q₂ hQ α x).trans hbound

end StrongDesign

end
