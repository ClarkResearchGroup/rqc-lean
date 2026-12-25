import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeDirection
import Misc.Designs.Sharpenings.MatchingsHoles.Criterion
import Misc.Designs.Sharpenings.MatchingsHoles.Positions
import Misc.Designs.Sharpenings.MatchingsHoles.SameDirection
import Misc.Designs.Sharpenings.MatchingsHoles.Statement

/-!
# Random perfect matchings, two queries: `3.19 ln n` layers for qubits

Two queries in opposite directions have advantage at most `42 q n^(3/2) ρ^T` with `ρ = (1 + 128/n)/m`, `m = 2 - u`, and
two in the same direction at most `11 n ρ'^T` with `ρ' = 11/20 + 3u/8 ≤ m^(-3/4)`, `u = 2/(q² + 1)`.

## Main results

* `matchingOppositeDirection_sharp`.
* **`twoDesignPerfectMatchingsLarge`**, `twoDesignPerfectMatchingsLargeEps`.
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

/-- `K ρ^T ≤ ε` in terms of logarithms. -/
theorem mul_pow_le_of_log {K ρ ε : ℝ} (hK : 0 < K) (hρ : 0 < ρ) (hε : 0 < ε) {T : ℕ}
    (h : log K + log (1 / ε) ≤ T * log (1 / ρ)) : K * ρ ^ T ≤ ε := by
  rw [← log_le_log_iff (mul_pos hK (pow_pos hρ T)) hε, log_mul hK.ne' (pow_pos hρ T).ne', log_pow]
  rw [one_div, one_div, log_inv, log_inv] at h
  linarith only [h]

/-- `(11/20 + 3u/8)⁴ (2 - u)³ ≤ 1`: the same direction is fast enough. -/
theorem three_mul_log_le (hq : 2 ≤ q) : 3 * log (2 - oneSiteProb q) ≤ 4 * log (1 / sameRate q) := by
  have h0 := oneSiteProb_pos q
  have h1 := oneSiteProb_le hq
  have hr : 0 < sameRate q := lt_of_lt_of_le (by norm_num) (sameRate_ge q)
  have hm : 0 < 2 - oneSiteProb q := by linarith only [h1]
  obtain ⟨v, hv, hu⟩ : ∃ v, 0 ≤ v ∧ oneSiteProb q = 2 / 5 - v := ⟨2 / 5 - oneSiteProb q, by linarith only [h1], by ring⟩
  have e : sameRate q = 7 / 10 - 3 / 8 * v := by
    change 11 / 20 + 3 * oneSiteProb q / 8 = _
    rw [hu]
    ring
  have e2 : 2 - oneSiteProb q = 8 / 5 + v := by rw [hu]; ring
  have h2 : (2 - oneSiteProb q) ^ 3 * sameRate q ^ 4 ≤ 1 := by
    have h3 : sameRate q * (2 - oneSiteProb q) ≤ 28 / 25 + v / 10 := by
      rw [e, e2]
      linarith only [sq_nonneg v]
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hr hm).le h3 3) hr.le
    have h5 : (28 / 25 + v / 10) ^ 3 * (7 / 10 - 3 / 8 * v) ≤ 1 := by
      linarith only [show (28 / 25 + v / 10) ^ 3 * (7 / 10 - 3 / 8 * v) = 307328 / 312500 - 32928 / 125000 * v -
        2940 / 25000 * v ^ 2 - 119 / 10000 * v ^ 3 - 3 / 8000 * v ^ 4 by ring, hv, pow_nonneg hv 2, pow_nonneg hv 3,
        pow_nonneg hv 4]
    rw [← e] at h5
    linarith only [h4, h5, show (2 - oneSiteProb q) ^ 3 * sameRate q ^ 4 =
      (sameRate q * (2 - oneSiteProb q)) ^ 3 * sameRate q by ring]
  have h8 := log_nonpos (by positivity) h2
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h8
  rw [one_div, log_inv]
  push_cast at h8
  linarith only [h8]

/-- The design property from the two error bounds, in terms of logarithms. -/
theorem isStrongDesign_matching_of_log [NeZero q] (hq : 2 ≤ q) (hn : Even n) (hn0 : 36 * ((q : ℝ) ^ 2 + 1) ≤ √n)
    (hn10 : 10 ≤ n) {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : 1 ≤ T)
    (hsame : log 11 + log n + log (1 / ε) ≤ T * log (1 / sameRate q))
    (hopp : log (42 * q) + 3 / 2 * log n + log (1 / ε) ≤ T * log (1 / layerRate n q)) :
    ApproxDesign.IsStrongDesign (ApproxDesign.scheduleLaw q (matchingSchedule n T)) 2 ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine (ApproxDesign.isStrongDesign_scheduleLaw_iff (matchingSchedule n T) 2 ε).2 ?_
  refine sErrLe_randLaw_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · refine (matchingSameDirection_sharp hq hn hn10 hT hQ x).trans ?_
    refine mul_pow_le_of_log (by positivity) (lt_of_lt_of_le (by norm_num) (sameRate_ge q)) hε ?_
    rw [log_mul (by norm_num) hn'.ne']
    exact hsame
  · refine (matchingOppositeDirection_sharp hq hn hn0 hT hQ x).trans ?_
    refine mul_pow_le_of_log (by positivity) (layerRate_pos hq) hε ?_
    have h11 : log (42 * q * (n * √n)) = log (42 * (q : ℝ)) + 3 / 2 * log n := by
      rw [log_mul (by positivity) (by positivity), log_mul hn'.ne' hs0.ne', log_sqrt hn'.le]
      ring
    rw [h11]
    exact hopp

/-- The numbers that both theorems need for `n ≥ (100 q)⁴`. -/
theorem large_sites (hq : 2 ≤ q) (hnq : (100 * q) ^ 4 ≤ n) :
    36 * ((q : ℝ) ^ 2 + 1) ≤ √n ∧ (200 : ℝ) ^ 4 ≤ n ∧ 1 / 3 ≤ log (2 - oneSiteProb q) ∧ 1 ≤ log (n : ℝ) ∧
      log (100 * (q : ℝ)) ≤ log n ∧ log (n : ℝ) ≤ 2 * √n ∧ log (42 * (q : ℝ)) + 1 / 2 ≤ log (100 * q) ∧
        log (11 : ℝ) + 1 ≤ 3 / 4 * log (100 * (q : ℝ)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnq' : (100 * (q : ℝ)) ^ 4 ≤ n := by exact_mod_cast hnq
  have hn1 : (200 : ℝ) ^ 4 ≤ n := le_trans (by gcongr; linarith only [hq']) hnq'
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn1
  have hsqrt : (100 * (q : ℝ)) ^ 2 ≤ √n := le_sqrt_of_sq_le (by rw [← pow_mul]; exact hnq')
  have hm : 3 / 2 ≤ 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
  refine ⟨le_trans (by nlinarith only [hq']) hsqrt, hn1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith only [hm]))
    have : (2 - oneSiteProb q)⁻¹ ≤ (3 / 2)⁻¹ := inv_anti₀ (by norm_num) hm
    linarith only [this, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
  · rw [le_log_iff_exp_le hn0]
    exact (exp_one_lt_three.le.trans (by norm_num)).trans hn1
  · refine log_le_log (by positivity) (le_trans ?_ hnq')
    exact le_self_pow₀ (by linarith only [hq']) (by norm_num)
  · have h5 := log_le_sub_one_of_pos (Real.sqrt_pos.2 hn0)
    rw [log_sqrt hn0.le] at h5
    linarith only [h5]
  · have h13 : log (100 * (q : ℝ)) = log (42 * q) + log (100 / 42) := by
      rw [← log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h14 := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 100 / 42 by norm_num)
    rw [h13]
    norm_num at h14 ⊢
    linarith only [h14]
  · have h2 : log (200 : ℝ) ≤ log (100 * q) := log_le_log (by norm_num) (by linarith only [hq'])
    have h3 : 4 * log (11 : ℝ) + 4 ≤ 3 * log 200 := by
      have h4 : log ((11 * 3 : ℝ) ^ 4) ≤ log (200 ^ 3) := log_le_log (by norm_num) (by norm_num)
      have h5 : 1 ≤ log (3 : ℝ) := by
        rw [le_log_iff_exp_le (by norm_num)]
        exact exp_one_lt_three.le
      rw [log_pow, log_pow, log_mul (by norm_num) (by norm_num)] at h4
      push_cast at h4
      linarith only [h4, h5]
    linarith only [h2, h3]

/-- The rate `ρ = (1 + 128/n)/m` costs at most a constant for a number of layers of order `log n`. -/
theorem sub_half_le_div_mul_log (hq : 2 ≤ q) (hnq : (100 * q) ^ 4 ≤ n) {X : ℝ} (hX : X ≤ 6 * √n) :
    X - 1 / 2 ≤ X / log (2 - oneSiteProb q) * log (1 / layerRate n q) := by
  obtain ⟨-, hn1, hLm, -, -, -, -, -⟩ := large_sites hq hnq
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn1
  have hm : 0 < 2 - oneSiteProb q := by linarith only [oneSiteProb_le hq]
  have hs1 : (40000 : ℝ) ≤ √n := le_sqrt_of_sq_le (le_trans (by norm_num) hn1)
  have hss := Real.mul_self_sqrt hn0.le
  have hrate : log (1 / layerRate n q) = log (2 - oneSiteProb q) - log (1 + 128 / n) := by
    unfold layerRate
    rw [one_div_div, log_div hm.ne' (by positivity)]
  have hlog : log (1 + 128 / (n : ℝ)) ≤ 128 / n := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 128 / n by positivity)
    linarith only [this]
  have hlog0 : 0 ≤ log (1 + 128 / (n : ℝ)) :=
    log_nonneg (by linarith only [show (0 : ℝ) ≤ 128 / n by positivity])
  rw [hrate, mul_sub, div_mul_cancel₀ _ (by linarith only [hLm])]
  have h7 : X / log (2 - oneSiteProb q) ≤ 18 * √n := by
    rw [div_le_iff₀ (by linarith only [hLm])]
    have h8 : 18 * √(n : ℝ) * (1 / 3) ≤ 18 * √n * log (2 - oneSiteProb q) :=
      mul_le_mul_of_nonneg_left hLm (by positivity)
    linarith only [h8, hX]
  have h9 := (mul_le_mul_of_nonneg_right h7 hlog0).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have h10 : 18 * √(n : ℝ) * (128 / n) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hn0]
    nlinarith only [hs1, hss]
  linarith only [h9, h10]

/-- **Random perfect matchings on many sites.** -/
theorem twoDesignPerfectMatchingsLarge : TwoDesignPerfectMatchingsLarge := by
  intro n q _ ε T hq hn hnq hε hε1 hT
  obtain ⟨hn36, hn1, hLm, hln, hlq, hln2, h42, h11⟩ := large_sites hq hnq
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn1
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hn10 : 10 ≤ n := by exact_mod_cast (show (10 : ℝ) ≤ n from le_trans (by norm_num) hn1)
  change (3 / 2 * log n + log (1 / ε) + log (100 * q)) / log (2 - oneSiteProb q) ≤ T at hT
  have hE : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε0]; linarith only [hε1])
  have hE2 : log (1 / ε) ≤ 1 / 2 * log n := by
    have h1 : 1 / ε ≤ √n := by rw [div_le_iff₀ hε0]; rwa [div_le_iff₀ hs0, mul_comm] at hε
    have h2 := log_le_log (by positivity) h1
    rw [log_sqrt hn0.le] at h2
    linarith only [h2]
  have hsr := three_mul_log_le hq
  set A := 3 / 2 * log n + log (1 / ε) + log (100 * q) with hA
  have hlq0 : 0 ≤ log (100 * (q : ℝ)) := by linarith only [h11, log_nonneg (show (1 : ℝ) ≤ 11 by norm_num)]
  have hA0 : 0 < A := by linarith only [hA, hln, hE, hlq0]
  have hLm0 : 0 < log (2 - oneSiteProb q) := by linarith only [hLm]
  have hT1 : 1 ≤ T := by exact_mod_cast (show (0 : ℝ) < T from lt_of_lt_of_le (div_pos hA0 hLm0) hT)
  refine isStrongDesign_matching_of_log hq hn hn36 hn10 hε0 hT1 ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_right hT (show 0 ≤ log (1 / sameRate q) by linarith only [hsr, hLm])
    have h2 : 3 / 4 * A ≤ A / log (2 - oneSiteProb q) * log (1 / sameRate q) := by
      rw [show A / log (2 - oneSiteProb q) * log (1 / sameRate q) =
        A * log (1 / sameRate q) / log (2 - oneSiteProb q) by ring, le_div_iff₀ hLm0]
      linarith only [mul_le_mul_of_nonneg_left hsr hA0.le]
    linarith only [h1, h2, hA, hE2, h11]
  · have h3 := sub_half_le_div_mul_log hq hnq (X := A) (by linarith only [hA, hE2, hlq, hln2])
    have h0 : 0 ≤ log (1 / layerRate n q) := by
      by_contra hneg
      have h5 := mul_nonpos_of_nonneg_of_nonpos (div_pos hA0 hLm0).le (not_le.1 hneg).le
      linarith only [h3, h5, hA, hln, hE, hlq0]
    linarith only [mul_le_mul_of_nonneg_right hT h0, h3, h42, hA]

/-- **Random perfect matchings on many sites, any error.** -/
theorem twoDesignPerfectMatchingsLargeEps : TwoDesignPerfectMatchingsLargeEps := by
  intro n q _ ε T hq hn hnq hε hε1 hT
  obtain ⟨hn36, hn1, hLm, hln, hlq, hln2, h42, h11⟩ := large_sites hq hnq
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn1
  have hn10 : 10 ≤ n := by exact_mod_cast (show (10 : ℝ) ≤ n from le_trans (by norm_num) hn1)
  have es : 11 / 20 + 3 / (4 * ((q : ℝ) ^ 2 + 1)) = sameRate q := by
    unfold sameRate
    field_simp
    ring
  rw [es] at hT
  change (3 / 2 * log n + log (100 * q)) / log (2 - oneSiteProb q) + log (1 / ε) / log (1 / sameRate q) ≤ T at hT
  have hE : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1])
  have hsr := three_mul_log_le hq
  set A := 3 / 2 * log n + log (100 * q) with hA
  have hlq0 : 0 ≤ log (100 * (q : ℝ)) := by linarith only [h11, log_nonneg (show (1 : ℝ) ≤ 11 by norm_num)]
  have hA0 : 0 < A := by linarith only [hA, hln, hlq0]
  have hLm0 : 0 < log (2 - oneSiteProb q) := by linarith only [hLm]
  have hLs : 0 < log (1 / sameRate q) := by linarith only [hsr, hLm]
  have hdiv := div_nonneg hE hLs.le
  have hT1 : 1 ≤ T := by
    exact_mod_cast (show (0 : ℝ) < T by linarith only [hT, div_pos hA0 hLm0, hdiv])
  refine isStrongDesign_matching_of_log hq hn hn36 hn10 hε hT1 ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_right hT hLs.le
    rw [add_mul, div_mul_cancel₀ _ hLs.ne'] at h1
    have h2 : 3 / 4 * A ≤ A / log (2 - oneSiteProb q) * log (1 / sameRate q) := by
      rw [show A / log (2 - oneSiteProb q) * log (1 / sameRate q) =
        A * log (1 / sameRate q) / log (2 - oneSiteProb q) by ring, le_div_iff₀ hLm0]
      linarith only [mul_le_mul_of_nonneg_left hsr hA0.le]
    linarith only [h1, h2, hA, hln, h11]
  · have hge : log (1 / sameRate q) ≤ log (1 / layerRate n q) := by
      have hu0 := oneSiteProb_pos q
      have hu1 := oneSiteProb_le hq
      have hsmall : 128 / (n : ℝ) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hn0 (by norm_num)]
        linarith only [hn1]
      have hr0 : 0 < sameRate q := lt_of_lt_of_le (by norm_num) (sameRate_ge q)
      refine log_le_log (by positivity) (one_div_le_one_div_of_le (layerRate_pos hq) ?_)
      have e : sameRate q = 11 / 20 + 3 * oneSiteProb q / 8 := rfl
      unfold layerRate
      rw [e, div_le_iff₀ (by linarith only [hu1])]
      nlinarith only [hsmall, hu0, hu1]
    have h1 := mul_le_mul_of_nonneg_right hT (hLs.le.trans hge)
    rw [add_mul] at h1
    have h2 : log (1 / ε) ≤ log (1 / ε) / log (1 / sameRate q) * log (1 / layerRate n q) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hge hdiv)
      rw [div_mul_cancel₀ _ hLs.ne']
    have h3 := sub_half_le_div_mul_log hq hnq (X := A) (by linarith only [hA, hlq, hln2, Real.sqrt_nonneg (n : ℝ)])
    linarith only [h1, h2, h3, h42, hA]

end StrongDesign

end
