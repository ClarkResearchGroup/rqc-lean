import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Results.ConstantsInternal

/-!
# Logarithms and polynomially bounded constants

Real-number inequalities for the constants of the `k`-design theorems. No operators appear in this file. `pfW q k` is
the overlap length of `Results/ConstantsInternal.lean`.

## Main definitions

* `PolyBdd f`: `f k` is nonnegative and at most `C k^m` for `k ≥ 2`.

## Main results

* `PolyBdd.add`, `PolyBdd.mul`, `PolyBdd.of_le`, and `PolyBdd.log_le`: the logarithm of a polynomially bounded
  function is at most `C log (2k)`.
* `pfW_le_log`, `pfW_le_twelve_log`: `pfW q k ≤ 15 log (2k)` and `pfW q k ≤ 12 log (2k)`.
* `mw_logs`: inequalities between `log (2nk/θ)` and `log (2k)`.
* `ma_ceil_le`, `ma_log_n_nonneg`, `ma_log_four`, `ma_log_four_le`: a ceiling, and bounds on `log n` and `log 4`.
-/

noncomputable section

namespace StrongKDesign

/-! ## Polynomially bounded functions of `k`, and the overlap length -/

section PolyBounded

variable {q k : ℕ}

/-- `f` is nonnegative and polynomially bounded on `k ≥ 2`. -/
def PolyBdd (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ d : ℕ, 0 ≤ c ∧ ∀ k : ℕ, 2 ≤ k → 0 ≤ f k ∧ f k ≤ c * (k : ℝ) ^ d

theorem polyBdd_const {a : ℝ} (ha : 0 ≤ a) : PolyBdd fun _ => a :=
  ⟨a, 0, ha, fun _ _ => ⟨ha, by simp⟩⟩

theorem polyBdd_cast : PolyBdd fun k => (k : ℝ) :=
  ⟨1, 1, zero_le_one, fun k _ => ⟨Nat.cast_nonneg k, by simp⟩⟩

theorem PolyBdd.add {f h : ℕ → ℝ} (hf : PolyBdd f) (hh : PolyBdd h) : PolyBdd fun k => f k + h k := by
  obtain ⟨c, d, hc, H⟩ := hf
  obtain ⟨c', d', hc', H'⟩ := hh
  refine ⟨c + c', max d d', add_nonneg hc hc', fun k hk => ⟨add_nonneg (H k hk).1 (H' k hk).1, ?_⟩⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [add_mul]
  exact add_le_add ((H k hk).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (le_max_left _ _)) hc))
    ((H' k hk).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (le_max_right _ _)) hc'))

theorem PolyBdd.mul {f h : ℕ → ℝ} (hf : PolyBdd f) (hh : PolyBdd h) : PolyBdd fun k => f k * h k := by
  obtain ⟨c, d, hc, H⟩ := hf
  obtain ⟨c', d', hc', H'⟩ := hh
  refine ⟨c * c', d + d', mul_nonneg hc hc', fun k hk => ⟨mul_nonneg (H k hk).1 (H' k hk).1, ?_⟩⟩
  have e : c * c' * (k : ℝ) ^ (d + d') = c * (k : ℝ) ^ d * (c' * (k : ℝ) ^ d') := by rw [pow_add]; ring
  rw [e]
  exact mul_le_mul (H k hk).2 (H' k hk).2 (H' k hk).1 (mul_nonneg hc (by positivity))

theorem PolyBdd.of_le {f h : ℕ → ℝ} (hf : PolyBdd f) (h0 : ∀ k, 2 ≤ k → 0 ≤ h k) (hle : ∀ k, 2 ≤ k → h k ≤ f k) :
    PolyBdd h := by
  obtain ⟨c, d, hc, H⟩ := hf
  exact ⟨c, d, hc, fun k hk => ⟨h0 k hk, (hle k hk).trans (H k hk).2⟩⟩

theorem one_le_log_two_mul (hk : 2 ≤ k) : 1 ≤ Real.log (2 * k) := by
  have h4 : (4 : ℝ) ≤ 2 * k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num) h4
  linarith

/-- The logarithm of a polynomially bounded function is `O(log(2k))`. -/
theorem PolyBdd.log_le {f : ℕ → ℝ} (hf : PolyBdd f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → Real.log (f k) ≤ C * Real.log (2 * k) := by
  obtain ⟨c, d, _, H⟩ := hf
  have hc1 : (1 : ℝ) ≤ max c 1 := le_max_right _ _
  have hlc := Real.log_nonneg hc1
  refine ⟨Real.log (max c 1) + d, by positivity, fun k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl := one_le_log_two_mul hk
  have hlk : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
  rcases (H k hk).1.lt_or_eq with h | h
  · have h1 : f k ≤ max c 1 * (k : ℝ) ^ d :=
      (H k hk).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 := Real.log_le_log h h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h3 := mul_le_mul_of_nonneg_left hl hlc
    have h4 := mul_le_mul_of_nonneg_left hlk (Nat.cast_nonneg (α := ℝ) d)
    rw [add_mul]
    linarith
  · rw [← h, Real.log_zero]
    have : 0 ≤ Real.log (max c 1) + d := by positivity
    positivity

theorem pfW_le_sq (hq : 2 ≤ q) (k : ℕ) : pfW q k ≤ 5 + 896 * k ^ 2 := by
  have h : Nat.clog q (896 * k ^ 2) ≤ 896 * k ^ 2 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by omega : 1 < q)).le
  unfold pfW
  omega

theorem pfW_le_log (hq : 2 ≤ q) (hk : 2 ≤ k) : (pfW q k : ℝ) ≤ 15 * Real.log (2 * k) := by
  have hl := one_le_log_two_mul hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h2 := Real.log_two_gt_d9
  have hlk : Real.log k ≤ Real.log (2 * k) := Real.log_le_log hk0 (by linarith)
  have hlk0 := Real.log_nonneg hk1
  have hclog : (Nat.clog q (896 * k ^ 2) : ℝ) ≤ 11 + 4 * Real.log k := by
    rw [← Real.natCeil_logb_natCast]
    have hx1 : (1 : ℝ) ≤ ((896 * k ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ 896 * k ^ 2 := by
        have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      exact_mod_cast this
    have hx0 : 0 ≤ Real.logb q ((896 * k ^ 2 : ℕ) : ℝ) :=
      Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q)) hx1
    have hb : Real.logb q ((896 * k ^ 2 : ℕ) : ℝ) ≤ 10 + 4 * Real.log k := by
      have hlq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
      have hlx : Real.log ((896 * k ^ 2 : ℕ) : ℝ) ≤ 10 * Real.log 2 + 2 * Real.log k := by
        have h3 : ((896 * k ^ 2 : ℕ) : ℝ) ≤ 2 ^ 10 * (k : ℝ) ^ 2 := by
          push_cast
          nlinarith [sq_nonneg (k : ℝ)]
        have h4 := Real.log_le_log (by linarith) h3
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h4
        push_cast at h4 ⊢
        linarith
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h5 := mul_le_mul_of_nonneg_left hlq (show (0 : ℝ) ≤ 10 + 4 * Real.log k by linarith)
      have h6 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 * Real.log 2 by linarith) hlk0
      nlinarith only [hlx, h5, h6]
    have := Nat.ceil_lt_add_one hx0
    push_cast at this hb ⊢
    linarith
  unfold pfW
  rw [Nat.cast_max]
  refine max_le (by push_cast; linarith) (hclog.trans (by linarith))

theorem polyBdd_pfW (hq : 2 ≤ q) : PolyBdd fun k => (pfW q k : ℝ) := by
  refine ((polyBdd_const (a := 5) (by norm_num)).add ((polyBdd_const (a := 896) (by norm_num)).mul
    (polyBdd_cast.mul polyBdd_cast))).of_le (fun _ _ => Nat.cast_nonneg _) fun k _ => ?_
  have h : (pfW q k : ℝ) ≤ 5 + 896 * (k : ℝ) ^ 2 := by exact_mod_cast pfW_le_sq hq k
  nlinarith only [h]

end PolyBounded

section OverlapLength

variable {q k : ℕ}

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
