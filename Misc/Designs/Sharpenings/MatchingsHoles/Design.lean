import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeDirection
import Misc.Designs.Sharpenings.MatchingsHoles.Criterion
import Misc.Designs.Sharpenings.MatchingsHoles.Positions
import Misc.Designs.Sharpenings.MatchingsHoles.SameDirection
import Misc.Designs.Sharpenings.MatchingsHoles.Statement

/-!
# Random perfect matchings, two queries: `2.67 ln n + 2.13 ln (1/ε)` layers for qubits

Let `u = 2/(q² + 1)` and `m = 2 - u`. Two queries in opposite directions have advantage at most `285 q² n r^j` after
`j + (s + 2)` layers, with `r = (1 + 33/n)/m` and `s` the number of layers in which `√n` differences decay,
`u^s √n ≥ 1 ≥ u^(s+1) √n`. Two in the same direction have at most `(q² + 1) n / m^T` after `T` layers, which is smaller.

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
theorem matchingOppositeDirection_sharp [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {s : ℕ}
    (hs : 1 ≤ oneSiteProb q ^ s * √n) (hs' : oneSiteProb q ^ (s + 1) * √n ≤ 1) (j : ℕ) {Q₁ Q₂ : Query}
    (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (matchingSchedule n (j + (s + 2))).advantage Q₁ Q₂ x ≤ 285 * (q : ℝ) ^ 2 * n * lateRate n q ^ j := by
  have h1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hnq
  have hmean : ∀ (g : Finset (Fin n) → ℝ) (V : Finset (Fin n)),
      ((matchingSchedule n (j + (s + 2))).orient Q₂).mean (fun S => suppEx q S fun φ => g (φ V)) =
        (layerOp q)^[j + (s + 2)] g V := by
    intro g V
    rw [← matchAvg_suppEx_eq_iterate]
    cases Q₂
    · exact matchAvg_reverse fun S => suppEx q S fun φ => g (φ V)
    · rfl
    · rfl
    · exact matchAvg_reverse fun S => suppEx q S fun φ => g (φ V)
  refine (matchingSchedule n (j + (s + 2))).advantage_opposite_le_osc hq h1 (everyTouched_matchSched hn (by omega)) hQ
    (fun g hg V W hV hW => ?_) x
  rw [hmean, hmean]
  exact abs_iterate_sub_le hq hn hnq hg hs hs' j hV hW

/-- The condition of `matchingSameDirection_sharp` for `n ≥ (20 q)⁴`. -/
theorem large_sites (hq : 2 ≤ q) (hnq : (20 * q) ^ 4 ≤ n) : 300000 ≤ oneSiteProb q ^ 2 * ((n : ℝ) - 2) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 320 * ((q : ℝ) ^ 2 + 1) ≤ √n := le_trans (by nlinarith only [hq']) (sq_le_sqrt_sites hnq)
  have h2 : (320 * ((q : ℝ) ^ 2 + 1)) ^ 2 ≤ n := (le_sqrt' (by positivity)).1 h1
  unfold oneSiteProb
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith only [h2, hq']

/-- **Two queries.** -/
theorem matchingAdvantage_sharp [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hnq : (20 * q) ^ 4 ≤ n) {s : ℕ}
    (hs : 1 ≤ oneSiteProb q ^ s * √n) (hs' : oneSiteProb q ^ (s + 1) * √n ≤ 1) (j : ℕ)
    (Q₁ Q₂ : Query) {α : Type} [Fintype α] [DecidableEq α] (x : Experiment n q α) :
    (matchingSchedule n (j + (s + 2))).advantage Q₁ Q₂ x ≤ 285 * (q : ℝ) ^ 2 * n * lateRate n q ^ j := by
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hn2 : 2 ≤ n := le_trans (le_trans (by omega) (Nat.le_self_pow (by norm_num) (20 * q))) hnq
    refine (matchingSameDirection_sharp hq hn (large_sites hq hnq) hn2 (by omega) hQ x).trans ?_
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hm : 0 < 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
    have hr := (lateRate_pos (n := n) hq).le
    have h3 : sameRate q ≤ lateRate n q := by
      unfold sameRate lateRate
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm.le
    have h4 : sameRate q ^ (j + (s + 2)) ≤ lateRate n q ^ j :=
      (pow_le_pow_left₀ (one_div_pos.2 hm).le h3 _).trans
        (pow_le_pow_of_le_one hr (by linarith only [lateRate_le hq hnq]) (by omega))
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)) h4
      (pow_nonneg (one_div_pos.2 hm).le _) (by positivity)
    nlinarith only [hq']
  · exact matchingOppositeDirection_sharp hq hn hnq hs hs' j hQ x

/-- The constant of the statement absorbs two layers. -/
theorem sq_growth_mul_le (hq : 2 ≤ q) : (2 - oneSiteProb q) ^ 2 * (285 * (q : ℝ) ^ 2) ≤ 375 * (q : ℝ) ^ 3 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e : 2 - oneSiteProb q = 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
    unfold oneSiteProb
    field_simp
    ring
  have h1 : 1140 * (q : ℝ) ^ 3 ≤ 375 * ((q : ℝ) ^ 2 + 1) ^ 2 := by
    rcases (show q = 2 ∨ q = 3 ∨ 4 ≤ q by omega) with rfl | rfl | h4
    · norm_num
    · norm_num
    · have h4' : (4 : ℝ) ≤ q := by exact_mod_cast h4
      have h5 : 4 * (q : ℝ) ^ 3 ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right h4' (by positivity)
      nlinarith only [h5, sq_nonneg (q : ℝ), pow_nonneg (show (0 : ℝ) ≤ q by positivity) 3]
  rw [e, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (q : ℝ) ^ 3 by positivity)]

/-- **Random perfect matchings on many sites.** -/
theorem twoDesignPerfectMatchingsLarge : TwoDesignPerfectMatchingsLarge := by
  intro n q _ ε T hq hn hnq hε hε1 hT
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have hs1 : 1600 ≤ √(n : ℝ) := le_trans (by nlinarith only [hq']) (sq_le_sqrt_sites hnq)
  have hs0 : 0 < √(n : ℝ) := by linarith only [hs1]
  have hn0 : (0 : ℝ) < n := Real.sqrt_pos.1 hs0
  have hu0 := oneSiteProb_pos q
  have hu := oneSiteProb_le hq
  have hm0 : 0 < 2 - oneSiteProb q := by linarith only [hu]
  have hinv : ((q : ℝ) ^ 2 + 1) / 2 = (oneSiteProb q)⁻¹ := by rw [oneSiteProb, inv_div]
  rw [hinv, log_inv] at hT
  change ((1 + log (2 - oneSiteProb q) / _) * _ + _ + _) / (log (2 - oneSiteProb q) - 33 / n) ≤ _ at hT
  -- the rate
  have hrate : log (lateRate n q) ≤ -(log (2 - oneSiteProb q) - 33 / n) := by
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 33 / n by positivity)
    rw [lateRate, log_div (by positivity) hm0.ne']
    linarith only [h2]
  have hL : 0 < log (2 - oneSiteProb q) - 33 / n := by
    have h1 := one_sub_inv_le_log_of_pos hm0
    have h2 : (2 - oneSiteProb q)⁻¹ ≤ (8 / 5)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hu])
    have h3 : 33 / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      nlinarith only [Real.mul_self_sqrt hn0.le, hs1]
    norm_num at h2
    linarith only [h1, h2, h3]
  have hlm : 0 < log (2 - oneSiteProb q) := log_pos (by linarith only [hu])
  have hlu : 0 < -log (oneSiteProb q) := neg_pos.2 (log_neg hu0 (by linarith only [hu]))
  rw [div_le_iff₀ hL] at hT
  -- the length of the last phase
  obtain ⟨s, hs, hs'⟩ := exists_scale hu0 hu (show 1 < √(n : ℝ) by linarith only [hs1])
  have h1 : (s : ℝ) * -log (oneSiteProb q) ≤ log n / 2 := by
    have := log_nonneg hs
    rw [log_mul (pow_pos hu0 s).ne' hs0.ne', log_pow, log_sqrt hn0.le] at this
    linarith only [this]
  have h2 : (s : ℝ) * log (2 - oneSiteProb q) ≤
      log (2 - oneSiteProb q) / (2 * -log (oneSiteProb q)) * log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hlu])]
    linarith only [mul_le_mul_of_nonneg_left h1 hlm.le]
  have h3 : 2 * log (2 - oneSiteProb q) + log (285 * (q : ℝ) ^ 2) ≤ log (375 * (q : ℝ) ^ 3) := by
    have := log_le_log (by positivity) (sq_growth_mul_le hq)
    rw [log_mul (by positivity) (by positivity), log_pow] at this
    exact_mod_cast this
  have h4 : 0 ≤ log (285 * (q : ℝ) ^ 2) := log_nonneg (by nlinarith only [hq'])
  have h5 : 0 ≤ log (1 / ε) := log_nonneg (one_le_one_div hε hε1)
  have h6 : 0 ≤ log (n : ℝ) := log_nonneg (by nlinarith only [Real.mul_self_sqrt hn0.le, hs1])
  have h7 : ((s : ℝ) + 2) * (33 / n) ≥ 0 := by positivity
  have h8 : s + 2 ≤ T := by
    have : (s : ℝ) + 2 ≤ T := le_of_mul_le_mul_right (by linarith only [hT, h2, h3, h4, h5, h6, h7]) hL
    exact_mod_cast this
  obtain ⟨j, rfl⟩ : ∃ j, T = j + (s + 2) := ⟨T - (s + 2), by omega⟩
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff (matchingSchedule n (j + (s + 2))) 2 ε).2 ?_
  refine sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => (matchingAdvantage_sharp hq hn hnq hs hs' j Q₁ Q₂ x).trans ?_
  have hρ := lateRate_pos (n := n) hq
  rw [← log_le_log_iff (by positivity) hε, log_mul (by positivity) (by positivity), log_mul (by positivity) hn0.ne',
    log_pow]
  push_cast at hT
  rw [one_div, log_inv] at hT
  linarith only [hT, h2, h3, h7, mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (α := ℝ) j)]

end StrongDesign

end
