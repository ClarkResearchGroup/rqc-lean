import EntropyRates.FirstOrderTerm.Sums
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rate note 3, Corollary 6.2: pure-real helpers for `BulkInst.lean`

Scalar lemmas for the instance of `bulk_comparison`, all in plain real variables:
* index shifts and elementary sums: `Σ_{m≥4} 1/(m−1) ≤ log d`, `Σ_{m=3}^d (m−1) ≤ d²/2`,
  `Σ_{m≥3} 1/(m(m−2)) ≤ 3/4`, `Σ_{m≥3} (m−1)/(m(m−2)) ≤ log d + 1/2` (telescoping);
* numerical constants: `e^{1/8} ≤ 1.13315`, `L_λ = (1/64)log(1/(1−e^{−λ/8})) ≤ 0.03396` for `λ ≥ 0.96776`,
  `log d/d ≤ 0.1732868` (`d ≥ 16`);
* the bracket's bound `b(m)` (`bGammaInst`) and the sums `Σ(m−1)z_mb(m)` and `E₁`, evaluated at the worst case
  (`d = 16`, `ξ = 1/8`, `ε = 1/33`).
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

/-! ## Scalar helpers -/

theorem bi_shift_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (F : ℝ → ℝ) :
    ∑ m ∈ Icc a b, F ((m : ℝ) - 1) = ∑ j ∈ Icc (a - 1) (b - 1), F (j : ℝ) := by
  apply Finset.sum_bij' (fun m (_ : m ∈ Icc a b) => m - 1)
    (fun j (_ : j ∈ Icc (a - 1) (b - 1)) => j + 1)
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro m hm; simp only [mem_Icc] at hm; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro m hm
    simp only [mem_Icc] at hm
    rw [Nat.cast_sub (by omega), Nat.cast_one]

/-- `Σ_{m=a}^d F(m−1) ≤ Σ_{j=1}^{d−1} F(j)` for `a ≥ 2`, `F ≥ 0` on `ℕ` -/
theorem bi_shift_le {a d : ℕ} (ha : 2 ≤ a) (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ j : ℕ, 0 ≤ F j) :
    ∑ m ∈ Icc a d, F ((m : ℝ) - 1) ≤ ∑ j ∈ Icc 1 (d - 1), F (j : ℝ) := by
  rw [bi_shift_eq (by omega) hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j _ _; exact hF j

/-- `Σ_{m=3}^d 1/(m−1) ≤ log d` -/
theorem bi_harm3 {d : ℕ} (hd : 3 ≤ d) :
    ∑ m ∈ Icc 3 d, 1 / ((m : ℝ) - 1) ≤ Real.log d := by
  have h := bi_shift_eq (a := 3) (b := d) (by omega) (by omega) (fun y => 1 / y)
  rw [h]
  exact sum_S3 d (by omega)

/-- `Σ_{m=3}^d (m−1) ≤ d²/2` -/
theorem bi_gauss (d : ℕ) : ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) ≤ (d : ℝ) ^ 2 / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    by_cases h : 3 ≤ n + 1
    · rw [Finset.sum_Icc_succ_top h]
      push_cast
      nlinarith
    · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity

/-- `Σ_{m=3}^n 1/(m(m−2)) ≤ 3/4 − 1/(2(n−1)) − 1/(2n)` -/
theorem bi_tel1 (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Icc 3 n, 1 / ((m : ℝ) * ((m : ℝ) - 2))
      ≤ 3 / 4 - 1 / (2 * ((n : ℝ) - 1)) - 1 / (2 * (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega)]; norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have key : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 2))
        = 1 / (2 * ((n : ℝ) - 1)) - 1 / (2 * ((n : ℝ) + 1)) := by
      have h1 : ((n : ℝ) - 1) ≠ 0 := by intro h; linarith
      have h2 : ((n : ℝ) + 1) ≠ 0 := by intro h; linarith
      have h3 : ((n : ℝ) + 1 - 2) ≠ 0 := by intro h; linarith
      rw [div_sub_div _ _ (mul_ne_zero two_ne_zero h1) (mul_ne_zero two_ne_zero h2),
        div_eq_div_iff (mul_ne_zero h2 h3) (mul_ne_zero (mul_ne_zero two_ne_zero h1)
          (mul_ne_zero two_ne_zero h2))]
      ring
    have e2 : ((n : ℝ) + 1 - 1) = n := by ring
    rw [key, e2]
    linarith

/-- `Σ_{m=3}^n [(m−1)/(m(m−2)) − 1/(m−1)] ≤ 1/2` -/
theorem bi_tel2 (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Icc 3 n, (((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2)) - 1 / ((m : ℝ) - 1))
      ≤ 1 / 2 - 1 / (((n : ℝ) - 1) * n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega)]; norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have key : ((n : ℝ) + 1 - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 2)) - 1 / ((n : ℝ) + 1 - 1)
        ≤ 1 / (((n : ℝ) - 1) * n) - 1 / (((n : ℝ) + 1 - 1) * ((n : ℝ) + 1)) := by
      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have e1 : ((n : ℝ) + 1 - 1) = n := by ring
      have e2 : ((n : ℝ) + 1 - 2) = n - 1 := by ring
      rw [e1, e2]
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf
      nlinarith [mul_pos h1 (by positivity : (0 : ℝ) < n), pow_pos h1 3, pow_pos (by positivity : (0 : ℝ) < n) 4]
    linarith

/-- `Σ_{m=3}^d (m−1)/(m(m−2)) ≤ log d + 1/2` -/
theorem bi_rho_sum {d : ℕ} (hd : 3 ≤ d) :
    ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2)) ≤ Real.log d + 1 / 2 := by
  have h1 := bi_tel2 d (by omega)
  have h2 := bi_harm3 hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 0 ≤ 1 / (((d : ℝ) - 1) * d) := by
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  have e : ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2))
      = ∑ m ∈ Icc 3 d, (((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2)) - 1 / ((m : ℝ) - 1))
        + ∑ m ∈ Icc 3 d, 1 / ((m : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _; ring
  rw [e]; linarith

/-! ## Numerical constants -/

/-- `L_l = (1/64) log(1/(1 − e^{−l/8})) ≤ 0.03396` for `l ≥ 0.96776` -/
theorem bi_L_le {l : ℝ} (hl : 0.96776 ≤ l) :
    1 / 64 * Real.log (1 / (1 - exp (-(l / 8)))) ≤ 0.03396 := by
  have ha : exp (-(l / 8)) ≤ exp (-0.12097) := exp_le_exp.mpr (by linarith)
  have hb : 1.1285819 ≤ exp 0.12097 := by
    have h := Real.sum_le_exp_of_nonneg (x := 0.12097) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hc : exp (-0.12097) ≤ 1 / 1.1285819 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have hy0 : 0 < 1 - exp (-(l / 8)) := by linarith
  have h1 : 1 / (1 - exp (-(l / 8))) ≤ 8.7772 := by
    rw [div_le_iff₀ hy0]; nlinarith
  have he1 := Real.exp_one_gt_d9
  have he2 : 1.18848 ≤ exp 0.17344 := by
    have h := Real.quadratic_le_exp_of_nonneg (x := 0.17344) (by norm_num)
    norm_num at h ⊢; linarith
  have he : 8.7772 ≤ exp 2.17344 := by
    have : exp 2.17344 = exp 1 * exp 1 * exp 0.17344 := by
      rw [← exp_add, ← exp_add]; norm_num
    rw [this]
    calc (8.7772 : ℝ) ≤ 2.7182818283 * 2.7182818283 * 1.18848 := by norm_num
      _ ≤ exp 1 * exp 1 * exp 0.17344 := by gcongr
  have hlog : Real.log (1 / (1 - exp (-(l / 8)))) ≤ 2.17344 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith
  linarith

/-- `log d / d ≤ 0.1732868` for `d ≥ 16` -/
theorem bi_logd_div {D : ℝ} (hD : 16 ≤ D) : Real.log D / D ≤ 0.1732868 := by
  have hD0 : 0 < D := by linarith
  have h1 : Real.log D = Real.log 16 + Real.log (D / 16) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have h2 := Real.log_le_sub_one_of_pos (show 0 < D / 16 by positivity)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  rw [div_le_iff₀ hD0]
  nlinarith

/-! ## The bracket bounds `b(m)` and their sums -/

/-- `b(m)` for `γ` (Lemma 5.2 (iii)) -/
def bGammaInst (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ := 1 / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2

theorem bi_zB_eq (d : ℕ) (τ : ℝ) (m : ℕ) :
    Covariance.zB d τ m = exp (-(1 * (τ / d) * ((m : ℝ) - 1))) := by
  unfold Covariance.zB; congr 1; ring

theorem bi_xm_eq (d : ℕ) (τ : ℝ) (m : ℕ) : xm d τ m = τ / d * ((m : ℝ) - 1) := by
  unfold xm; ring

/-- `Σ_{m≥3} (m−1)z_m b(m) ≤ log d + 1/2 + τ/2` for `γ` -/
theorem bi_Sb_gamma {d : ℕ} (hd : 16 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * Covariance.zB d τ m * bGammaInst d τ m
      ≤ Real.log d + 1 / 2 + τ / 2 := by
  have key : ∀ m ∈ Icc 3 d, ((m : ℝ) - 1) * Covariance.zB d τ m * bGammaInst d τ m
      ≤ ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2 * ((m : ℝ) - 1) := by
    intro m hm
    have hm' := (Finset.mem_Icc.mp hm).1
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm'
    unfold bGammaInst
    rw [bi_zB_eq]
    have hE := Real.exp_le_one_iff.2 (neg_nonpos.2 (by
      have : 0 ≤ (m : ℝ) - 1 := by linarith
      positivity : (0 : ℝ) ≤ 1 * (τ / d) * ((m : ℝ) - 1)))
    have hA : 0 ≤ ((m : ℝ) - 1) * (1 / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2) := by
      have : 0 < (m : ℝ) - 2 := by linarith
      have : 0 < (m : ℝ) - 1 := by linarith
      positivity
    have e : ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2 * ((m : ℝ) - 1)
        = ((m : ℝ) - 1) * (1 / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2) := by ring
    rw [e]
    nlinarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := bi_rho_sum (d := d) (by omega)
  have h2 := bi_gauss d
  have h3 : τ / (d : ℝ) ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) ≤ τ / 2 := by
    calc τ / (d : ℝ) ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) ≤ τ / (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = τ / 2 := by field_simp
  linarith

/-- `E₁` for `γ` (before evaluation) -/
theorem bi_E1_gamma {d : ℕ} (hd : 16 ≤ d) {τ : ℝ} (hτ : 0 < τ) (hτd : τ ≤ d / 8)
    {l cc ηb : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 ≤ cc) :
    ∑ m ∈ Icc 3 d, τ / d * exp (-(l * xm d τ m)) * (cc + xm d τ m * ηb ^ 2 / 2) * bGammaInst d τ m
      ≤ cc * (τ / d * (3 / 4) + τ / d / d / l)
        + ηb ^ 2 / 2 * (4 / 3 * (1 / 64 * Real.log (1 / (1 - exp (-(l / 8))))) + τ / d / d / l ^ 2) := by
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set ξ := τ / (d : ℝ) with hξ
  have hξ0 : 0 < ξ := div_pos hτ hd0
  have hξ8 : ξ ≤ 1 / 8 := by rw [hξ, div_le_iff₀ hd0]; linarith
  set E : ℕ → ℝ := fun m => exp (-(l * ξ * ((m : ℝ) - 1))) with hEdef
  have key : ∀ m ∈ Icc 3 d,
      ξ * exp (-(l * xm d τ m)) * (cc + xm d τ m * ηb ^ 2 / 2) * bGammaInst d τ m
      ≤ cc * ξ * (1 / ((m : ℝ) * ((m : ℝ) - 2))) + cc * (ξ / d) * (ξ * E m)
        + ηb ^ 2 / 2 * (4 / 3) * (ξ ^ 2 * (E m / ((m : ℝ) - 1)))
        + ηb ^ 2 / 2 * (ξ / d) * (ξ ^ 2 * (((m : ℝ) - 1) * E m)) := by
    intro m hm
    have hm' := (Finset.mem_Icc.mp hm).1
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm'
    have hy : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hy2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    unfold bGammaInst
    rw [bi_xm_eq]
    have e1 : τ / (d : ℝ) ^ 2 = ξ / d := by rw [hξ]; ring
    have eE : exp (-(l * (ξ * ((m : ℝ) - 1)))) = E m := by
      simp only [hEdef]; congr 1; ring
    rw [e1, eE]
    have hE : E m ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have hE0 : 0 < E m := exp_pos _
    have ha : E m / ((m : ℝ) * ((m : ℝ) - 2)) ≤ 1 / ((m : ℝ) * ((m : ℝ) - 2)) :=
      div_le_div_of_nonneg_right hE (by positivity)
    have hb : ((m : ℝ) - 1) * E m / ((m : ℝ) * ((m : ℝ) - 2)) ≤ 4 / 3 * (E m / ((m : ℝ) - 1)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : 3 * ((m : ℝ) - 1) ^ 2 ≤ 4 * ((m : ℝ) * ((m : ℝ) - 2)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hE0.le]
    have eq : ξ * E m * (cc + ξ * ((m : ℝ) - 1) * ηb ^ 2 / 2) * (1 / ((m : ℝ) * ((m : ℝ) - 2)) + ξ / d)
        = cc * ξ * (E m / ((m : ℝ) * ((m : ℝ) - 2))) + cc * (ξ / d) * (ξ * E m)
          + ηb ^ 2 / 2 * ξ ^ 2 * (((m : ℝ) - 1) * E m / ((m : ℝ) * ((m : ℝ) - 2)))
          + ηb ^ 2 / 2 * (ξ / d) * (ξ ^ 2 * (((m : ℝ) - 1) * E m)) := by ring
    rw [eq]
    have c1 := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ cc * ξ)
    have c2 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ηb ^ 2 / 2 * ξ ^ 2)
    nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hS1 : ξ * ∑ m ∈ Icc 3 d, E m ≤ 1 / l := by
    have h := bi_shift_le (a := 3) (d := d) (by norm_num) (by omega)
      (fun y => exp (-(l * ξ * y))) (fun j => (exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left h hξ0.le).trans (sum_S1 hξ0 hl (d - 1))
  have hS2 : ξ ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * E m ≤ 1 / l ^ 2 := by
    have h := bi_shift_le (a := 3) (d := d) (by norm_num) (by omega)
      (fun y => y * exp (-(l * ξ * y))) (fun j => mul_nonneg (Nat.cast_nonneg j) (exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (sum_S2 hξ0 hl (d - 1))
  have hS4 : ξ ^ 2 * ∑ m ∈ Icc 3 d, E m / ((m : ℝ) - 1)
      ≤ 1 / 64 * Real.log (1 / (1 - exp (-(l / 8)))) := by
    have h := bi_shift_le (a := 3) (d := d) (by norm_num) (by omega)
      (fun y => exp (-(l * ξ * y)) / y) (fun j => div_nonneg (exp_pos _).le (Nat.cast_nonneg j))
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (sum_S4 hξ0 hξ8 hl hl1 (d - 1))
  have hT : ∑ m ∈ Icc 3 d, 1 / ((m : ℝ) * ((m : ℝ) - 2)) ≤ 3 / 4 := by
    have h := bi_tel1 d (by omega)
    have : 0 < (d : ℝ) - 1 := by linarith
    have : 0 ≤ 1 / (2 * ((d : ℝ) - 1)) := by positivity
    have : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
    linarith
  have i1 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ cc * ξ)
  have i2 := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ cc * (ξ / d))
  have i4 := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ ηb ^ 2 / 2 * (ξ / d))
  have e1 : cc * (ξ / d) * (1 / l) = cc * (ξ / d / l) := by ring
  have e2 : ηb ^ 2 / 2 * (ξ / d) * (1 / l ^ 2) = ηb ^ 2 / 2 * (ξ / d / l ^ 2) := by ring
  nlinarith

/-! ## Numerical evaluation of the `ε²`-parts -/

theorem bi_eta_sq {ε ηb : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hη0 : 0 ≤ ηb)
    (hη : ηb ≤ ε + 2.1 * ε ^ 2) : ηb ^ 2 ≤ 1.13133 * ε ^ 2 ∧ ηb ≤ 0.03224 := by
  have h1 : ε + 2.1 * ε ^ 2 ≤ 1.0636364 * ε := by nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem bi_exp_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.0009) : exp x ≤ 1.001 := by
  have h := Real.exp_bound' hx0 (by linarith) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith

/-- `E₁ ≤ 0.2442ε²` for `γ` -/
theorem bi_num_E1_gamma {ε cc ηb ξ t2 : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hc0 : 0 ≤ cc)
    (hc : cc ≤ 2.1 * ε ^ 2) (hη0 : 0 ≤ ηb) (hη : ηb ≤ ε + 2.1 * ε ^ 2) (hξ0 : 0 ≤ ξ) (hξ8 : ξ ≤ 1 / 8)
    (ht0 : 0 ≤ t2) (ht : t2 ≤ 1 / 128) :
    cc * (ξ * (3 / 4) + t2 / (1 - ηb))
        + ηb ^ 2 / 2 * (4 / 3 * (1 / 64 * Real.log (1 / (1 - exp (-((1 - ηb) / 8))))) + t2 / (1 - ηb) ^ 2)
      ≤ 0.2442 * ε ^ 2 := by
  obtain ⟨hη2, hη1⟩ := bi_eta_sq hε0 hε hη0 hη
  have hl : (0.96776 : ℝ) ≤ 1 - ηb := by linarith
  have hL := bi_L_le hl
  have hX1 : ξ * (3 / 4) + t2 / (1 - ηb) ≤ 1 / 8 * (3 / 4) + 1 / 128 / 0.96776 := by gcongr
  have hX2 : 4 / 3 * (1 / 64 * Real.log (1 / (1 - exp (-((1 - ηb) / 8))))) + t2 / (1 - ηb) ^ 2
      ≤ 4 / 3 * 0.03396 + 1 / 128 / 0.96776 ^ 2 := by gcongr
  have hX1' : 0 ≤ ξ * (3 / 4) + t2 / (1 - ηb) := by
    positivity
  have hLn : 0 ≤ 1 / 64 * Real.log (1 / (1 - exp (-((1 - ηb) / 8)))) := by
    have h1 : 0 < exp (-((1 - ηb) / 8)) := exp_pos _
    have h2 : exp (-((1 - ηb) / 8)) < 1 := by rw [exp_lt_one_iff]; linarith
    have : 1 ≤ 1 / (1 - exp (-((1 - ηb) / 8))) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have := Real.log_nonneg this
    positivity
  have hX2' : 0 ≤ 4 / 3 * (1 / 64 * Real.log (1 / (1 - exp (-((1 - ηb) / 8))))) + t2 / (1 - ηb) ^ 2 := by
    positivity
  have i1 := mul_le_mul hc hX1 hX1' (by positivity)
  have i2 := mul_le_mul (div_le_div_of_nonneg_right hη2 (by norm_num : (0 : ℝ) ≤ 2)) hX2 hX2'
    (by positivity)
  linarith

/-- `E₂ + E₄ ≤ 1.4449ε²` for `γ` (`K_ν = 1.3827ε²`, `K_B = 0.0107ε²`, `K_Θ = 4/3`, `ν_* = 1.037ε²`,
`A_* = 1.002`, `B_* = 0.008ε²`) -/
theorem bi_num_E24_gamma {ε q ηb t2 LD : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hq0 : 0 ≤ q)
    (hq : q ≤ ε) (hη0 : 0 ≤ ηb) (hη : ηb ≤ ε + 2.1 * ε ^ 2) (ht : t2 ≤ 1 / 128)
    (hLD : t2 * LD ≤ 1 / 8 * 0.1732868) :
    1.001 * (1.3827 * ε ^ 2 / (1 - 1.037 * ε ^ 2) + t2 * LD * (0.0107 * ε ^ 2))
        + 1.001 * ηb * (4 / 3) * (1.037 * ε ^ 2 / (1 - ηb - 1.037 * ε ^ 2) ^ 2
          + t2 * (1.002 * q + 0.008 * ε ^ 2) / (1 - ηb - 1.037 * ε ^ 2))
      ≤ 1.4449 * ε ^ 2 := by
  obtain ⟨hη2, hη1⟩ := bi_eta_sq hε0 hε hη0 hη
  have he2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith
  have he0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hν : 0 < 1 - 1.037 * ε ^ 2 := by nlinarith
  have hl2 : (0.966808 : ℝ) ≤ 1 - ηb - 1.037 * ε ^ 2 := by nlinarith
  have a1 : 1.3827 * ε ^ 2 / (1 - 1.037 * ε ^ 2) ≤ 1.384018 * ε ^ 2 := by
    rw [div_le_iff₀ hν]; nlinarith
  have b1 : ηb * (1.037 * ε ^ 2 / (1 - ηb - 1.037 * ε ^ 2) ^ 2)
      ≤ 0.03224 * 1.037 * ε ^ 2 / 0.966808 ^ 2 := by
    rw [mul_div_assoc']
    calc ηb * (1.037 * ε ^ 2) / (1 - ηb - 1.037 * ε ^ 2) ^ 2
        ≤ 0.03224 * (1.037 * ε ^ 2) / 0.966808 ^ 2 := by
          gcongr
      _ = 0.03224 * 1.037 * ε ^ 2 / 0.966808 ^ 2 := by ring
  have b2 : ηb * (t2 * (1.002 * q + 0.008 * ε ^ 2) / (1 - ηb - 1.037 * ε ^ 2))
      ≤ 1 / 128 * (1.002 * 1.0636364 * ε ^ 2 + 0.03224 * 0.008 * ε ^ 2) / 0.966808 := by
    have h1 : ηb * (1.002 * q + 0.008 * ε ^ 2) ≤ 1.002 * 1.0636364 * ε ^ 2 + 0.03224 * 0.008 * ε ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hη1 he0]
    calc ηb * (t2 * (1.002 * q + 0.008 * ε ^ 2) / (1 - ηb - 1.037 * ε ^ 2))
        = t2 * (ηb * (1.002 * q + 0.008 * ε ^ 2)) / (1 - ηb - 1.037 * ε ^ 2) := by ring
      _ ≤ 1 / 128 * (1.002 * 1.0636364 * ε ^ 2 + 0.03224 * 0.008 * ε ^ 2) / 0.966808 := by
          gcongr
  have e : 1.001 * (1.384018 * ε ^ 2 + 1 / 8 * 0.1732868 * (0.0107 * ε ^ 2))
      + 1.001 * (4 / 3) * (0.03224 * 1.037 * ε ^ 2 / 0.966808 ^ 2
        + 1 / 128 * (1.002 * 1.0636364 * ε ^ 2 + 0.03224 * 0.008 * ε ^ 2) / 0.966808)
      ≤ 1.4449 * ε ^ 2 := by
    norm_num; nlinarith
  have eq : 1.001 * ηb * (4 / 3) * (1.037 * ε ^ 2 / (1 - ηb - 1.037 * ε ^ 2) ^ 2
          + t2 * (1.002 * q + 0.008 * ε ^ 2) / (1 - ηb - 1.037 * ε ^ 2))
      = 1.001 * (4 / 3) * (ηb * (1.037 * ε ^ 2 / (1 - ηb - 1.037 * ε ^ 2) ^ 2)
          + ηb * (t2 * (1.002 * q + 0.008 * ε ^ 2) / (1 - ηb - 1.037 * ε ^ 2))) := by ring
  rw [eq]
  nlinarith

theorem bi_pow_eq {θ : ℝ} (hθ : 0 < θ) (t : ℕ) (a : ℝ) :
    θ ^ t = exp a * exp ((t : ℝ) * Real.log θ - a) := by
  rw [← exp_add, add_sub_cancel, Real.exp_nat_mul, Real.exp_log hθ]

/-! ## The process instances -/

end FirstOrderTerm
