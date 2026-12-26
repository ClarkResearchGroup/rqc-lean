import Designs.Strong.Additive.HigherMoments.Matchings.Constants

/-!
# Uniformly random pairs: the constants at the path gap `1/5`

The block length `mqB` and the threshold `mqK` of `Designs/Strong/Additive/HigherMoments/Matchings/Constants.lean` at `γ = 1/5`,
a lower bound for the path gap for every `q`.

## Main results

* `log_mqK_fifth`: `log mqK ≤ 142 log 2 + 3 log (1 + log q)`;
* `mqB_fifth_le`: the block length is at most `108 log(2k)`, for every `q`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten

variable {n q k : ℕ}

theorem locC_fifth (hq : 2 ≤ q) : locC q (1 / 5) ≤ 3200 * (1 + Real.log q) := by
  have := rs_log_q_nonneg hq
  have e : locC q (1 / 5) = 1128 + 3200 * Real.log q := by
    unfold locC
    ring
  rw [e]
  linarith

theorem staticC_fifth (hq : 2 ≤ q) : staticC q (1 / 5) ≤ 4665600 * (1 + Real.log q) := by
  have := locC_fifth hq
  unfold staticC
  linarith

theorem crossC_le (hq : 2 ≤ q) : crossC q ≤ 2 ^ 101 * (1 + Real.log q) := by
  have hx := rs_log_q_nonneg hq
  have e : crossC q = (1 + sdR) * (6 + 8 * Real.log q) + 128 * 36 * 66 * (131 / 65) * Real.log q := by
    unfold crossC
    ring
  have e2 : (2 : ℝ) ^ 101 = 16 * (1 + sdR) := by
    unfold sdR
    norm_num
  have hP : (1000000 : ℝ) ≤ 1 + sdR := by
    unfold sdR
    norm_num
  rw [e, e2]
  have h := mul_nonneg (sub_nonneg.2 hP) hx
  linarith only [h, hP, hx]

/-- `log mqK ≤ 142 log 2 + 3 log (1 + log q)`, in terms of `s = √(1 + log q)`. -/
theorem log_mqK_fifth (hq : 2 ≤ q) {s : ℝ} (hs : 1 ≤ s) (hsq : 1 + Real.log q = s ^ 2) :
    Real.log (mqK q (1 / 5)) ≤ 142 * Real.log 2 + 6 * Real.log s := by
  have hx := rs_log_q_nonneg hq
  have hl := locC_fifth hq
  have hc := crossC_le hq
  have hm0 := matchCountC_nonneg hq (1 / 5)
  have hl0 := locC_nonneg (by omega : 1 ≤ q) (1 / 5)
  have hs0 : 0 < s := by linarith
  rw [hsq] at hl hc
  have h1 : matchCountC q (1 / 5) + 1 ≤ 2 ^ 120 * s ^ 4 := by
    have h2 := mul_le_mul hc hl hl0 (by positivity)
    have h3 : 1 ≤ s ^ 4 := one_le_pow₀ hs
    unfold matchCountC
    rw [show (2 : ℝ) ^ 120 = 524288 * 2 ^ 101 by norm_num]
    have h4 : 1 * s ^ 4 ≤ 2 ^ 101 * s ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h2, h3, h4]
  have h5 : 6000 * (6 * (10 + 63 * Real.log q)) ≤ 2268000 * s ^ 2 := by linarith only [hsq, hx]
  have h6 := mul_le_mul h5 h1 (by linarith) (by positivity)
  have hK : (mqK q (1 / 5) : ℝ) ≤ 2 ^ 142 * s ^ 6 := by
    have h7 : (mqK q (1 / 5) : ℝ) ≤ 6000 * (6 * (10 + 63 * Real.log q)) * (matchCountC q (1 / 5) + 1) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h8 : 1 ≤ s ^ 6 := one_le_pow₀ hs
    have h9 : 1 * s ^ 6 ≤ 2 ^ 120 * s ^ 6 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [show (2 : ℝ) ^ 142 = 4194304 * 2 ^ 120 by norm_num]
    linarith only [h6, h7, h8, h9]
  have hK0 : (0 : ℝ) < mqK q (1 / 5) := by exact_mod_cast one_le_mqK hq (1 / 5)
  have h := Real.log_le_log hK0 hK
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  exact_mod_cast h

/-- The block length at the path gap `1/5` is at most `108 log(2k)`, for every `q`. -/
theorem mqB_fifth_le {k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : (mqB q k (1 / 5) : ℝ) ≤ 108 * Real.log (2 * k) := by
  have hl2 := Real.log_two_gt_d9
  have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK1 := one_le_mqK hq (1 / 5)
  have hK0 : (0 : ℝ) < mqK q (1 / 5) := by exact_mod_cast hK1
  have e2k : Real.log (2 * k) = Real.log 2 + Real.log k := Real.log_mul (by norm_num) hk0.ne'
  have hpf := pfW_le_twelve_log hq hk
  unfold mqB
  rw [Nat.cast_max]
  refine max_le (hpf.trans (by linarith)) ?_
  have hK : Real.log (mqK q (1 / 5)) ≤ 142 * Real.log 2 + 3 * Real.log q := by
    have h1 : 1 ≤ √(1 + Real.log q) := Real.one_le_sqrt.2 (by linarith)
    have h := log_mqK_fifth hq h1 (Real.sq_sqrt (by linarith)).symm
    rw [Real.log_sqrt (by linarith)] at h
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log q by linarith)]
  rw [← Real.natCeil_logb_natCast]
  have hb : Real.logb q ((mqK q (1 / 5) * k ^ 3 : ℕ) : ℝ) ≤ 145 + 5 * Real.log k := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    push_cast
    rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow]
    have h1 := mul_le_mul_of_nonneg_left hlq (show 0 ≤ 142 + 5 * Real.log k by linarith)
    have h2 := mul_le_mul_of_nonneg_left hl2.le (show 0 ≤ Real.log k by linarith)
    push_cast
    linarith
  have h0 : 0 ≤ Real.logb q ((mqK q (1 / 5) * k ^ 3 : ℕ) : ℝ) := by
    refine Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q)) ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (pow_ne_zero 3 (by omega)))
  have := Nat.ceil_lt_add_one h0
  linarith

end StrongKDesign

end
