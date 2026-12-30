import Designs.Weak.Relative.HigherMoments.EveryCircuit.WindowLinks

/-!
# One formula for the constant

The constant of the theorem for all fixed circuits is a chain of definitions: `linearConst` for the constants `windowL
q`, `windowA q`, `windowTau q`, `windowC q`, `windowClasses q` of the bound for one window. This file bounds it by
`exp (3000 q^6)`.

Nearly all of it comes from the eighth power of `blockConst q = exp (4 (9 + 86 q^6))` in `stepC q`, which is `exp (288 +
2752 q^6)`. With `x = q^6 ≥ 64`, every other factor is at most `exp (j x)` for a small number `j`, because a power of
`q` with an exponent up to 6 is at most `x`, and `x ≤ exp x`.

## Main definitions and results

* `linearConst q L a τ C m`: the constant that follows from a bound for one window with the constants `L a τ C m`.
* `stepC_le`, `inv_windowTau_le`, `windowC_le`: bounds for the parts.
* **`linearConst_window_le`**: the constant for the bound of `WindowLinks.lean` is at most `exp (3000 q^6)`.
-/

noncomputable section

namespace StrongKDesign

/-- The constant that follows from a bound for one window with the constants `L a τ C m` (`OneWindowBound`). -/
def linearConst (q : ℕ) (L a τ C : ℝ) (m : ℕ) : ℝ :=
  10 ^ 24 * (q : ℝ) ^ 6 * (1 + Real.log q) ^ 2 * (1 + Real.log L) * (1 + m * (C + 1) / τ) / a ^ 2

variable {q : ℕ}

theorem sixty_four_le_pow (hq : 2 ≤ q) : (64 : ℝ) ≤ (q : ℝ) ^ 6 := by
  have h : (2 : ℝ) ^ 6 ≤ (q : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) 6
  exact le_trans (by norm_num) h

/-- Powers of `q` up to the sixth are at most `q^6`. -/
theorem pow_le_pow_six (hq : 2 ≤ q) {j : ℕ} (hj : j ≤ 6) : (q : ℝ) ^ j ≤ (q : ℝ) ^ 6 :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hj

theorem log_le_pow_six (hq : 2 ≤ q) : Real.log q ≤ (q : ℝ) ^ 6 :=
  (Real.log_le_self (Nat.cast_nonneg q)).trans (by simpa only [pow_one] using pow_le_pow_six hq (j := 1) (by norm_num))

/-- Numbers up to `10^19` are at most `exp x` for `x ≥ 64`. -/
theorem le_exp_of_le {x : ℝ} (hx : 64 ≤ x) {y : ℝ} (hy : y ≤ 10 ^ 19) : y ≤ Real.exp x := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ 64 ≤ Real.exp 1 ^ 64 := pow_le_pow_left₀ (by norm_num) h1 64
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (((64 : ℕ) : ℝ) * 1) ≤ Real.exp x := Real.exp_le_exp.2 (by push_cast; linarith only [hx])
  exact hy.trans (le_trans (by norm_num) (h2.trans h3))

/-- A number times `x` is at most `exp (2 x)`. -/
theorem mul_le_exp_two_mul {x : ℝ} (hx : 64 ≤ x) {y : ℝ} (hy : y ≤ 10 ^ 19) : y * x ≤ Real.exp (2 * x) := by
  have h1 : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  rw [two_mul, Real.exp_add]
  exact mul_le_mul (le_exp_of_le hx hy) h1 (by linarith only [hx]) (Real.exp_pos x).le

theorem smallSetB_le (hq : 2 ≤ q) : smallSetB q 3 ≤ Real.exp (2 * (q : ℝ) ^ 6) := by
  have hx := sixty_four_le_pow hq
  have h1 := pow_le_pow_six hq (j := 4) (by norm_num)
  refine le_trans ?_ (mul_le_exp_two_mul hx (y := 4000) (by norm_num))
  unfold smallSetB edgeB
  push_cast
  rw [← pow_mul, show 2 * 2 = 4 from rfl]
  linarith only [hx, h1]

theorem smallSetC_le (hq : 2 ≤ q) : smallSetC q 3 ≤ 8000 * Real.exp (72 * (q : ℝ) ^ 6) := by
  have hx := sixty_four_le_pow hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hlog : Real.log q ≤ q := Real.log_le_self hq0.le
  have h5 := pow_le_pow_six hq (j := 5) (by norm_num)
  have h1' := pow_le_pow_six hq (j := 1) (by norm_num)
  rw [pow_one] at h1'
  have hB : edgeB q = 2 * (q : ℝ) ^ 4 + 2 := by
    unfold edgeB
    push_cast
    ring
  have h1 : ((q : ℝ) ^ (2 * 3)) ^ edgeB q ≤ Real.exp (24 * (q : ℝ) ^ 6) := by
    rw [Real.rpow_def_of_pos (pow_pos hq0 _), hB, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have h2 : Real.log q * (2 * (q : ℝ) ^ 4 + 2) ≤ q * (2 * (q : ℝ) ^ 4 + 2) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have h3 : (q : ℝ) * (2 * (q : ℝ) ^ 4 + 2) = 2 * (q : ℝ) ^ 5 + 2 * q := by ring
    push_cast
    linarith only [h2, h3, h5, h1']
  have h2 : edgeC q 3 ≤ 20 * Real.exp (24 * (q : ℝ) ^ 6) := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : (0 : ℝ) ≤ edgeC q 3 := zero_le_one.trans (one_le_edgeC (by omega) 3)
  calc smallSetC q 3 ≤ (20 * Real.exp (24 * (q : ℝ) ^ 6)) ^ 3 := pow_le_pow_left₀ h3 h2 3
    _ = 8000 * Real.exp (72 * (q : ℝ) ^ 6) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
        ring_nf

/-- The main part of the constant. -/
theorem stepC_le (hq : 2 ≤ q) : stepC q ≤ Real.exp (2760 * (q : ℝ) ^ 6) := by
  have hx := sixty_four_le_pow hq
  have h1 : (blockConst q * blockConst q) ^ 4 ≤ Real.exp (2757 * (q : ℝ) ^ 6) := by
    unfold blockConst
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith only [hx]
  have h2 : (q : ℝ) ^ (2 * 4) ≤ Real.exp (2 * (q : ℝ) ^ 6) := by
    have h3 := pow_le_pow_six hq (j := 4) (by norm_num)
    have h4 : (q : ℝ) ^ 6 ≤ Real.exp ((q : ℝ) ^ 6) := by linarith only [Real.add_one_le_exp ((q : ℝ) ^ 6)]
    rw [mul_comm 2 4, pow_mul, two_mul, Real.exp_add, ← pow_two]
    exact pow_le_pow_left₀ (by positivity) (h3.trans h4) 2
  have h3 : (q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3 ≤ 80000 * Real.exp (2757 * (q : ℝ) ^ 6) := by
    calc (q : ℝ) ^ (2 * 4) * 10 * smallSetC q 3
        ≤ Real.exp (2 * (q : ℝ) ^ 6) * 10 * (8000 * Real.exp (72 * (q : ℝ) ^ 6)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (by norm_num)) (smallSetC_le hq)
            (zero_le_one.trans (one_le_smallSetC (by omega) 3)) (by positivity)
      _ = 80000 * Real.exp (2 * (q : ℝ) ^ 6 + 72 * (q : ℝ) ^ 6) := by
          rw [Real.exp_add]
          ring
      _ ≤ 80000 * Real.exp (2757 * (q : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hx])) (by norm_num)
  have h4 := le_exp_of_le hx (y := 120960) (by norm_num)
  calc stepC q ≤ 120960 * Real.exp (2757 * (q : ℝ) ^ 6) := by
        unfold stepC
        linarith only [h1, h3]
    _ ≤ Real.exp ((q : ℝ) ^ 6) * Real.exp (2757 * (q : ℝ) ^ 6) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ ≤ Real.exp (2760 * (q : ℝ) ^ 6) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [hx])

/-- The exponent of the links is not too small. -/
theorem inv_windowTau_le (hq : 2 ≤ q) : (windowTau q)⁻¹ ≤ Real.exp (2769 * (q : ℝ) ^ 6) := by
  have hx := sixty_four_le_pow hq
  have hB : 0 < smallSetB q 3 := zero_lt_one.trans_le (one_le_smallSetB q 3)
  have hC : 0 < stepC q := (pow_pos (zero_lt_one.trans_le (one_le_blockConst q)) 4).trans_le
    (blockConst_pow_le_stepC (by omega))
  have h1 : (windowTau q)⁻¹ = 40960000 * (smallSetB q 3 ^ 4 * stepC q) := by
    unfold windowTau readTau readSigma stepS stepc stepB
    field_simp
    norm_num
  have h2 : smallSetB q 3 ^ 4 ≤ Real.exp (8 * (q : ℝ) ^ 6) := by
    refine (pow_le_pow_left₀ hB.le (smallSetB_le hq) 4).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [h1]
  calc 40960000 * (smallSetB q 3 ^ 4 * stepC q)
      ≤ Real.exp ((q : ℝ) ^ 6) * (Real.exp (8 * (q : ℝ) ^ 6) * Real.exp (2760 * (q : ℝ) ^ 6)) :=
        mul_le_mul (le_exp_of_le hx (by norm_num)) (mul_le_mul h2 (stepC_le hq) hC.le (Real.exp_pos _).le)
          (mul_nonneg (pow_nonneg hB.le 4) hC.le) (Real.exp_pos _).le
    _ = Real.exp (2769 * (q : ℝ) ^ 6) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

theorem log_windowL_le (hq : 2 ≤ q) : Real.log (windowL q) ≤ 20992 * (q : ℝ) ^ 6 := by
  have h : Real.log (windowL q) = 20992 * Real.log q := by
    unfold windowL gateL
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (log_le_pow_six hq) (by norm_num)

/-- The price of one block. -/
theorem windowC_le (hq : 2 ≤ q) : windowC q ≤ 600000 * (q : ℝ) ^ 6 := by
  have hx := sixty_four_le_pow hq
  have hC : 0 < stepC q := (pow_pos (zero_lt_one.trans_le (one_le_blockConst q)) 4).trans_le
    (blockConst_pow_le_stepC (by omega))
  have h1 : Real.log (stepC q) ≤ 2760 * (q : ℝ) ^ 6 := (Real.log_le_iff_le_exp hC).2 (stepC_le hq)
  have h2 : Real.log (gateL q) ≤ 20992 * (q : ℝ) ^ 6 := log_windowL_le hq
  unfold windowC readCost
  linarith only [hx, h1, h2]

/-- **The constant of the theorem for all fixed circuits is at most `exp (3000 q^6)`.** -/
theorem linearConst_window_le (hq : 2 ≤ q) :
    linearConst q (windowL q) (windowA q) (windowTau q) (windowC q) (windowClasses q) ≤
      Real.exp (3000 * (q : ℝ) ^ 6) := by
  have hx := sixty_four_le_pow hq
  have h := stepBounds hq (one_le_gateL (one_le_two.trans hq)) (gateAverageBound_gateL hq)
  have hL : 1 ≤ windowL q := h.one_le_L
  have hτ : 0 < windowTau q := h.readTau_pos
  have hC : 0 ≤ windowC q := by
    have h0 := h.readCost_nonneg
    unfold windowC
    linarith only [h0]
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlL : 0 ≤ Real.log (windowL q) := Real.log_nonneg hL
  have hi : 0 ≤ (windowTau q)⁻¹ := inv_nonneg.2 hτ.le
  have h1 : (10 : ℝ) ^ 24 * (q : ℝ) ^ 6 ≤ Real.exp (3 * (q : ℝ) ^ 6) := by
    have h := mul_le_mul (le_exp_of_le hx (y := 10 ^ 12) (by norm_num))
      (mul_le_exp_two_mul hx (y := 10 ^ 12) (by norm_num)) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at h
    exact le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring_nf)))
  have h2 : (1 + Real.log q) ^ 2 ≤ Real.exp (4 * (q : ℝ) ^ 6) := by
    have h : 1 + Real.log q ≤ Real.exp (2 * (q : ℝ) ^ 6) :=
      le_trans (by linarith only [log_le_pow_six hq, hx]) (mul_le_exp_two_mul hx (y := 2) (by norm_num))
    refine (pow_le_pow_left₀ (by linarith only [hlq]) h 2).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h3 : 1 + Real.log (windowL q) ≤ Real.exp (2 * (q : ℝ) ^ 6) :=
    le_trans (by linarith only [log_windowL_le hq, hx]) (mul_le_exp_two_mul hx (y := 20993) (by norm_num))
  have h4 : 1 + (windowClasses q : ℝ) * (windowC q + 1) / windowTau q ≤ Real.exp (2772 * (q : ℝ) ^ 6) := by
    have h5 : 5 * (windowC q + 1) ≤ Real.exp (2 * (q : ℝ) ^ 6) :=
      le_trans (by linarith only [windowC_le hq, hx]) (mul_le_exp_two_mul hx (y := 3000005) (by norm_num))
    have h6 := mul_le_mul h5 (inv_windowTau_le hq) hi (Real.exp_pos _).le
    rw [← Real.exp_add] at h6
    have h7 : (1 : ℝ) ≤ Real.exp (2 * (q : ℝ) ^ 6 + 2769 * (q : ℝ) ^ 6) := Real.one_le_exp (by positivity)
    have h8 := mul_le_mul_of_nonneg_right (le_exp_of_le hx (y := 2) (by norm_num))
      (Real.exp_pos (2 * (q : ℝ) ^ 6 + 2769 * (q : ℝ) ^ 6)).le
    rw [← Real.exp_add] at h8
    have h9 : ((windowClasses q : ℕ) : ℝ) = 5 := by norm_num [windowClasses]
    rw [h9, div_eq_mul_inv]
    refine le_trans (by linarith only [h6, h7]) (h8.trans (le_of_eq (by ring_nf)))
  have h5 : 0 ≤ (windowClasses q : ℝ) * (windowC q + 1) / windowTau q :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hC])) hτ.le
  unfold linearConst
  rw [show windowA q = 1 from rfl, one_pow, div_one]
  calc _ ≤ Real.exp (3 * (q : ℝ) ^ 6) * Real.exp (4 * (q : ℝ) ^ 6) * Real.exp (2 * (q : ℝ) ^ 6) *
        Real.exp (2772 * (q : ℝ) ^ 6) := by
        gcongr
    _ = Real.exp (2781 * (q : ℝ) ^ 6) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (3000 * (q : ℝ) ^ 6) := Real.exp_le_exp.2 (by linarith only [hx])

end StrongKDesign

end
