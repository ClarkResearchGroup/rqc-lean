import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeDirection
import Misc.Designs.Sharpenings.MatchingsHoles.Criterion
import Misc.Designs.Sharpenings.MatchingsHoles.Positions
import Misc.Designs.Sharpenings.MatchingsHoles.SameDirection
import Misc.Designs.Sharpenings.MatchingsHoles.Statement

/-!
# Random perfect matchings, two queries: `3.19 ln n + 2.13 ln (1/ε)` layers for qubits

Two queries in opposite directions have advantage at most `42 q n^(3/2) ρ^T` with `ρ = (1 + 128/n)/m`, `m = 2 - u`, and
two in the same direction at most `(q² + 1) n / m^T`, `u = 2/(q² + 1)`, which is smaller for large `n`.

## Main results

* `matchingOppositeDirection_sharp`, `matchingAdvantage_sharp`.
* **`twoDesignPerfectMatchingsLarge`**.
-/

open Finset

noncomputable section

namespace StrongDesign

open Real StrongKDesign

variable {n q : ℕ}

/-- **Two queries in opposite directions.** -/
theorem matchingOppositeDirection_sharp [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hn0 : 36 * ((q : ℝ) ^ 2 + 1) ≤ √n)
    {T : ℕ} (hT : 1 ≤ T) {Q₁ Q₂ : Query} (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) :
    (matchingSchedule n T).advantage Q₁ Q₂ x ≤ 42 * q * (n * √n) * layerRate n q ^ T := by
  have h1 : 1 ≤ n := by
    have : 0 < √(n : ℝ) := lt_of_lt_of_le (by positivity) hn0
    exact_mod_cast Real.sqrt_pos.1 this
  have hmean : ∀ (g : Finset (Fin n) → ℝ) (V : Finset (Fin n)),
      ((matchingSchedule n T).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) = (layerOp q)^[T] g V := by
    intro g V
    rw [← matchAvg_suppEx_eq_iterate]
    cases Q₂
    · exact matchAvg_reverse fun S => suppEx q S fun φ => g (φ V)
    · rfl
    · rfl
    · exact matchAvg_reverse fun S => suppEx q S fun φ => g (φ V)
  refine (matchingSchedule n T).advantage_opposite_le_osc hq h1 (everyTouched_matchSched hn hT) hQ
    (fun g hg V W hV hW => ?_) x
  rw [hmean, hmean]
  exact abs_iterate_sub_le hq hn hn0 hg hT hV hW

/-- The numbers needed for `n ≥ (20 q)⁴`. -/
theorem large_sites (hq : 2 ≤ q) (hnq : (20 * q) ^ 4 ≤ n) :
    100 * ((q : ℝ) ^ 2 + 1) ≤ √n ∧ 300000 ≤ oneSiteProb q ^ 2 * ((n : ℝ) - 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnq' : (20 * (q : ℝ)) ^ 4 ≤ n := by exact_mod_cast hnq
  have h1 : 320 * ((q : ℝ) ^ 2 + 1) ≤ √n :=
    le_trans (by nlinarith only [hq']) (le_sqrt_of_sq_le (show ((20 * (q : ℝ)) ^ 2) ^ 2 ≤ n by rw [← pow_mul]; exact hnq'))
  refine ⟨le_trans (by nlinarith only [hq']) h1, ?_⟩
  have h2 : (320 * ((q : ℝ) ^ 2 + 1)) ^ 2 ≤ n := (le_sqrt' (by positivity)).1 h1
  unfold oneSiteProb
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith only [h2, hq']

/-- **Two queries.** -/
theorem matchingAdvantage_sharp [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {T : ℕ} (hT : 1 ≤ T)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (matchingSchedule n T).advantage Q₁ Q₂ x ≤ 42 * q * (n * √n) * layerRate n q ^ T := by
  obtain ⟨h1, h2⟩ := large_sites hq hnq
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hn2 : 2 ≤ n := le_trans (le_trans (by omega) (Nat.le_self_pow (by norm_num) (20 * q))) hnq
    refine (matchingSameDirection_sharp hq hn h2 hn2 hT hQ x).trans ?_
    have hm : 0 < 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
    have h3 : sameRate q ≤ layerRate n q := by
      unfold sameRate layerRate
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm.le
    refine mul_le_mul ?_ (pow_le_pow_left₀ (one_div_pos.2 hm).le h3 T) (pow_nonneg (one_div_pos.2 hm).le T) (by positivity)
    have h4 : (q : ℝ) ^ 2 + 1 ≤ 42 * q * √n := by
      have h5 := mul_le_mul_of_nonneg_right hq' (Real.sqrt_nonneg (n : ℝ))
      linarith only [h1, h5, sq_nonneg (q : ℝ)]
    have h6 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h6]
  · exact matchingOppositeDirection_sharp hq hn (le_trans (by nlinarith only [sq_nonneg (q : ℝ)]) h1) hT hQ x

/-- **Random perfect matchings on many sites.** -/
theorem twoDesignPerfectMatchingsLarge : TwoDesignPerfectMatchingsLarge := by
  intro n q _ ε T hq hn hnq hε hε1 hT
  obtain ⟨h1, -⟩ := large_sites hq hnq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs1 : 100 ≤ √(n : ℝ) := by linarith only [h1, sq_nonneg (q : ℝ)]
  have hs0 : 0 < √(n : ℝ) := by linarith only [hs1]
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hs0
  have hn1 : (10000 : ℝ) ≤ n := by nlinarith only [Real.mul_self_sqrt hn0.le, hs1]
  change _ / (log (2 - oneSiteProb q) - 128 / n) ≤ _ at hT
  have hm : 3 / 2 ≤ 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
  have hm0 : 0 < 2 - oneSiteProb q := by linarith only [hm]
  have hL : 0 < log (2 - oneSiteProb q) - 128 / n := by
    have h2 := one_sub_inv_le_log_of_pos hm0
    have h3 : (2 - oneSiteProb q)⁻¹ ≤ (3 / 2)⁻¹ := inv_anti₀ (by norm_num) hm
    have h4 : 128 / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      linarith only [hn1]
    norm_num at h3
    linarith only [h2, h3, h4]
  have hK : log (42 * q * (n * √n)) = 3 / 2 * log n + log (42 * (q : ℝ)) := by
    rw [log_mul (by positivity) (by positivity), log_mul hn0.ne' hs0.ne', log_sqrt hn0.le]
    ring
  have hrate : log (layerRate n q) ≤ -(log (2 - oneSiteProb q) - 128 / n) := by
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 128 / n by positivity)
    rw [layerRate, log_div (by positivity) hm0.ne']
    linarith only [h2]
  have hE : 0 ≤ log (1 / ε) := log_nonneg (one_le_one_div hε hε1)
  have hA : 0 < 3 / 2 * log n + log (1 / ε) + log (42 * (q : ℝ)) := by
    have h2 : 0 < log (n : ℝ) := log_pos (by linarith only [hn1])
    have h3 : 0 ≤ log (42 * (q : ℝ)) := log_nonneg (by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith only [this])
    linarith only [h2, h3, hE]
  have hT1 : 1 ≤ T := by exact_mod_cast (show (0 : ℝ) < T from lt_of_lt_of_le (div_pos hA hL) hT)
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff (matchingSchedule n T) 2 ε).2 ?_
  refine sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => (matchingAdvantage_sharp hq hn hnq hT1 Q₁ Q₂ x).trans ?_
  have hρ : 0 < layerRate n q := layerRate_pos hq
  rw [← log_le_log_iff (by positivity) hε, log_mul (by positivity) (by positivity), log_pow, hK]
  rw [div_le_iff₀ hL, one_div, log_inv] at hT
  linarith only [hT, mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (α := ℝ) T)]

end StrongDesign

end
