import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Results.ConstantsInternal

/-!
# Logarithms in the constants

Real-number inequalities for the constants of the `k`-design theorems. No operators appear in this file. `pfW q k` is
the overlap length of `Results/ConstantsInternal.lean`.

## Main results

* `one_le_log_two_mul`: `1 ≤ log (2k)` for `k ≥ 2`.
* `pfW_le_twelve_log`: `pfW q k ≤ 12 log (2k)`.
* `mw_logs`: inequalities between `log (2nk/θ)` and `log (2k)`.
* `ma_ceil_le`, `ma_log_n_nonneg`, `ma_log_four`, `ma_log_four_le`: a ceiling, and bounds on `log n` and `log 4`.
-/

noncomputable section

namespace StrongKDesign

/-! ## The overlap length -/

section OverlapLength

variable {q k : ℕ}

theorem one_le_log_two_mul (hk : 2 ≤ k) : 1 ≤ Real.log (2 * k) := by
  have h4 : (4 : ℝ) ≤ 2 * k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num) h4
  linarith

/-- `pfW q k ≤ 12 log(2k)`. -/
theorem pfW_le_twelve_log (hq : 2 ≤ q) (hk : 2 ≤ k) : (pfW q k : ℝ) ≤ 12 * Real.log (2 * k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 := Real.log_two_gt_d9
  have hL : 2 * Real.log 2 ≤ Real.log (2 * k) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * k)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
    simpa using h
  set m := 896 * k ^ 2 with hm
  have hm1 : 1 < m := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  set c := Nat.clog 2 m with hc
  have hcq : Nat.clog q m ≤ c := Nat.clog_anti_left (by norm_num) hq
  have hc1 : 1 ≤ c := Nat.clog_pos (by norm_num) hm1
  have hpow : 2 ^ (c - 1) < m := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm1
    simpa [hc, Nat.pred_eq_sub_one] using this
  have hpowR : (2 : ℝ) ^ (c - 1) ≤ 2 ^ 8 * (2 * (k : ℝ)) ^ 2 := by
    have h1 : (2 : ℝ) ^ (c - 1) ≤ (m : ℝ) := by exact_mod_cast hpow.le
    refine h1.trans ?_
    rw [hm]
    push_cast
    nlinarith
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [Nat.cast_sub hc1] at hlog
  push_cast at hlog
  have hcR : (c : ℝ) ≤ 12 * Real.log (2 * k) := by
    have h1 : ((c : ℝ) - 9) * Real.log 2 ≤ 2 * Real.log (2 * k) := by linarith
    by_cases h9 : (c : ℝ) ≤ 9
    · linarith
    · have h2 : ((c : ℝ) - 9) * (69 / 100) ≤ ((c : ℝ) - 9) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  unfold pfW
  rw [Nat.cast_max, max_le_iff]
  refine ⟨?_, ?_⟩
  · push_cast
    linarith
  · exact le_trans (by exact_mod_cast hcq) hcR

end OverlapLength

/-! ## Logarithms of the size and of the accuracy -/

section Accuracy

variable {n k : ℕ} {θ : ℝ}

/-- `log (2nk/θ) ≥ 1`, `log (2k) ≥ 1`, `log (2k) ≤ log (2nk/θ)` and `log (2nk/(θ²/4)) ≤ 2 log (2nk/θ)`. -/
theorem mw_logs (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    1 ≤ Real.log (2 * n * k / θ) ∧ 1 ≤ Real.log (2 * k) ∧ Real.log (2 * k) ≤ Real.log (2 * n * k / θ) ∧
      Real.log (2 * n * k / (θ ^ 2 / 4)) ≤ 2 * Real.log (2 * n * k / θ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_two_gt_d9
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hL : 1 ≤ Real.log (2 * k) := h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have h2k : (2 * k : ℝ) ≤ 2 * n * k / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith
  have hLΛ := Real.log_le_log (by positivity) h2k
  refine ⟨hL.trans hLΛ, hL, hLΛ, ?_⟩
  have hX : (0 : ℝ) < 2 * n * k / θ := by positivity
  have h8 : 4 / θ ≤ 2 * n * k / θ := div_le_div_of_nonneg_right (by nlinarith) hθ.le
  have e : (2 * n * k / (θ ^ 2 / 4) : ℝ) = (2 * n * k / θ) * (4 / θ) := by
    field_simp
  rw [e, Real.log_mul hX.ne' (by positivity)]
  linarith [Real.log_le_log (by positivity) h8]

end Accuracy

section LogFour

variable {n : ℕ} {θ : ℝ}

theorem ma_ceil_le {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) : (⌈a⌉₊ : ℝ) ≤ b + 1 :=
  (Nat.cast_le.mpr (Nat.ceil_mono h)).trans (Nat.ceil_lt_add_one hb).le

theorem ma_log_n_nonneg (n : ℕ) : 0 ≤ Real.log n := Real.log_natCast_nonneg n

theorem ma_log_four : (13 : ℝ) / 10 ≤ Real.log 4 ∧ Real.log 4 ≤ 14 / 10 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  constructor <;> linarith

theorem ma_log_four_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) : Real.log 4 ≤ Real.log (1 / θ) := by
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ hθ]
  linarith

end LogFour

end StrongKDesign

end
