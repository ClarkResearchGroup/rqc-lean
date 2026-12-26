import EntropyRates.FirstOrderTerm.Brackets
import EntropyRates.FirstOrderTerm.Drift
import EntropyRates.FirstOrderTerm.Regroup
import EntropyRates.FirstOrderTerm.Sums
import EntropyRates.Covariance.PivotMoments
import RqcLean.Spectral.PowerSums
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bulk of the covariance comparison

`d = k + 3`, `τ = tau3 B t`, `q = |p₃|/p₂`, `W_m = Covariance.Wm`, `x = τ(m−1)/d`, `z = e^{−x}`:
* `bulk_gamma`: `Σ_{m≥3} W_m|ζ_m^tγ_m − z_mγ_m^B| ≤ (τq/d²)(0.508 + 2.354 log d + 0.508τ) + 1.735ε²`.

Proof. With `γ_m = ρ₁Θe^{e} − 1`, `γ_m^B = ρ₁Θ − 1` (`Θ = e^{−τ/d²}`, `e` small by `Covariance.P3_theta`) and
`ζ_m^t = z(1 + q_s x σ_m) + r` (`drift`),

`ζ^tγ − zγ^B = z q_s x σ γ^B + r γ^B + ζ^t ρ₁Θ(e^{e} − 1)`.

Here `|γ^B| ≤ b_m = 1/(m(m−2)) + τ/d²` (`gammaB_bound`), and with `ξ = τ/d`, `j = m − 1` (`bulk_point`):
* the first term is at most `1.016 q(τ/d²) j b_m`, and `Σ j b_m ≤ log d + 1/2 + τ/2`;
* the second is at most `ξ(c + 0.1901η̄²) b_m`, and `Σ b_m ≤ 3/4 + ξ ≤ 7/8`;
* the third is at most `(4/3)·1.001·(νξe^{−λx} + (τ/d²)ω W_m)`, with `Σ ξe^{−λx} ≤ 1/λ` and `Σ W_m ≤ log d`.
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

/-! ## Sums and numbers -/

private theorem bi_shift_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (F : ℝ → ℝ) :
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
private theorem bi_shift_le {a d : ℕ} (ha : 2 ≤ a) (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ j : ℕ, 0 ≤ F j) :
    ∑ m ∈ Icc a d, F ((m : ℝ) - 1) ≤ ∑ j ∈ Icc 1 (d - 1), F (j : ℝ) := by
  rw [bi_shift_eq (by omega) hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j _ _; exact hF j

/-- `Σ_{m=3}^d 1/(m−1) ≤ log d` -/
private theorem bi_harm3 {d : ℕ} (hd : 3 ≤ d) :
    ∑ m ∈ Icc 3 d, 1 / ((m : ℝ) - 1) ≤ Real.log d := by
  have h := bi_shift_eq (a := 3) (b := d) (by omega) (by omega) (fun y => 1 / y)
  rw [h]
  exact sum_S3 d (by omega)

/-- `Σ_{m=3}^d (m−1) ≤ d²/2` -/
private theorem bi_gauss (d : ℕ) : ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) ≤ (d : ℝ) ^ 2 / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    by_cases h : 3 ≤ n + 1
    · rw [Finset.sum_Icc_succ_top h]
      push_cast
      nlinarith
    · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity

/-- `Σ_{m=3}^n 1/(m(m−2)) ≤ 3/4 − 1/(2(n−1)) − 1/(2n)` -/
private theorem bi_tel1 (n : ℕ) (hn : 2 ≤ n) :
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
private theorem bi_tel2 (n : ℕ) (hn : 2 ≤ n) :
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
private theorem bi_rho_sum {d : ℕ} (hd : 3 ≤ d) :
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

/-- `log d / d ≤ 0.1732868` for `d ≥ 16` -/
private theorem bi_logd_div {D : ℝ} (hD : 16 ≤ D) : Real.log D / D ≤ 0.1732868 := by
  have hD0 : 0 < D := by linarith
  have h1 : Real.log D = Real.log 16 + Real.log (D / 16) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have h2 := Real.log_le_sub_one_of_pos (show 0 < D / 16 by positivity)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  rw [div_le_iff₀ hD0]
  nlinarith

private theorem bi_eta_sq {ε ηb : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hη0 : 0 ≤ ηb)
    (hη : ηb ≤ ε + 2.1 * ε ^ 2) : ηb ^ 2 ≤ 1.13133 * ε ^ 2 ∧ ηb ≤ 0.03224 := by
  have h1 : ε + 2.1 * ε ^ 2 ≤ 1.0636364 * ε := by nlinarith
  constructor
  · nlinarith
  · nlinarith

private theorem bi_exp_small {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 0.0009) : exp x ≤ 1.001 := by
  have h := Real.exp_bound' hx0 (by linarith) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith

private theorem bi_pow_eq {θ : ℝ} (hθ : 0 < θ) (t : ℕ) (a : ℝ) :
    θ ^ t = exp a * exp ((t : ℝ) * Real.log θ - a) := by
  rw [← exp_add, add_sub_cancel, Real.exp_nat_mul, Real.exp_log hθ]

/-- the bound `b_m = 1/(m(m−2)) + τ/d²` on the Brownian bracket -/
private def bG (d : ℕ) (τ : ℝ) (m : ℕ) : ℝ := 1 / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2

/-- `Σ_{m≥3} (m−1)b_m ≤ log d + 1/2 + τ/2` -/
private theorem sum_mul_bG {d : ℕ} (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * bG d τ m ≤ Real.log d + 1 / 2 + τ / 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have e : ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) * bG d τ m
      = ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 2))
        + τ / (d : ℝ) ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold bG; ring
  have h3 : τ / (d : ℝ) ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) ≤ τ / 2 := by
    calc τ / (d : ℝ) ^ 2 * ∑ m ∈ Icc 3 d, ((m : ℝ) - 1) ≤ τ / (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (bi_gauss d) (by positivity)
      _ = τ / 2 := by field_simp
  rw [e]
  linarith only [h3, bi_rho_sum hd]

/-- `Σ_{m≥3} b_m ≤ 3/4 + τ/d` -/
private theorem sum_bG {d : ℕ} (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ m ∈ Icc 3 d, bG d τ m ≤ 3 / 4 + τ / d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hd3]
  have h1 := bi_tel1 d (by omega)
  have h2 : 0 ≤ 1 / (2 * ((d : ℝ) - 1)) := div_nonneg zero_le_one (by linarith only [hd3])
  have h3 : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
  have hc : ((Icc 3 d).card : ℝ) ≤ d := by
    rw [Nat.card_Icc]; exact_mod_cast (show d + 1 - 3 ≤ d by omega)
  have h4 : ((Icc 3 d).card : ℝ) * (τ / (d : ℝ) ^ 2) ≤ τ / d := by
    calc ((Icc 3 d).card : ℝ) * (τ / (d : ℝ) ^ 2) ≤ d * (τ / (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = τ / d := by field_simp
  unfold bG
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith only [h1, h2, h3, h4]

/-- `y e^{−(1−η)y} ≤ 0.3802` for `η ≤ 0.0323` -/
private theorem mul_exp_neg_le {η y : ℝ} (hη : η ≤ 0.0323) :
    y * exp (-((1 - η) * y)) ≤ 0.3802 := by
  have hl : 0 < 1 - η := by linarith only [hη]
  have h1 : (1 - η) * y ≤ exp ((1 - η) * y - 1) := by
    have := Real.add_one_le_exp ((1 - η) * y - 1); linarith only [this]
  have h2 : (1 - η) * y * exp (-((1 - η) * y)) ≤ exp (-1) := by
    calc (1 - η) * y * exp (-((1 - η) * y))
        ≤ exp ((1 - η) * y - 1) * exp (-((1 - η) * y)) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (-1) := by rw [← exp_add]; congr 1; ring
  have h3 := Real.exp_neg_one_lt_d9
  by_contra hcon
  have h4 := mul_lt_mul_of_pos_left (not_le.mp hcon) hl
  nlinarith only [h2, h3, h4, hη]

/-! ## One value of `m` -/

/-- One term of the sum: the drift part, the drift remainder, and the change of the bracket. -/
private theorem bulk_point {W ξ t2 D j x z ζ g A E e b qsv q σ cc η ν r : ℝ}
    (hD : 0 < D) (hξ0 : 0 ≤ ξ) (ht2 : t2 = ξ / D) (hj0 : 0 ≤ j) (hx : x = ξ * j) (hz : z = exp (-x))
    (hW0 : 0 ≤ W) (hWx : W * x ≤ ξ) (hWm : W * j ≤ 1) (hσ : σ ≤ 1.016 * j / D) (hσ0 : 0 ≤ σ)
    (hdr1 : |ζ - z * (1 + qsv * x * σ)| ≤ z * (x * cc + x ^ 2 * η ^ 2 * exp (x * η) / 2))
    (hdr2 : |ζ - z| ≤ z * x * η * exp (x * η)) (hζ0 : 0 ≤ ζ)
    (hg : g = A - 1) (hb : |g| ≤ b) (hA0 : 0 ≤ A) (hA : A ≤ 4 / 3) (hE : E = exp e)
    (he : |e| ≤ x * ν + r) (hr0 : 0 ≤ r) (hr : exp r ≤ 1.001) (hqs : |qsv| ≤ q)
    (hc0 : 0 ≤ cc) (hη0 : 0 ≤ η) (hη : η ≤ 0.0323) (hν0 : 0 ≤ ν) (hl : 0 ≤ 1 - 2 * η - ν) :
    W * |ζ * (A * E - 1) - z * g|
      ≤ 1.016 * (q * t2) * (j * b) + ξ * (cc + 0.1901 * η ^ 2) * b
        + 4 / 3 * 1.001 * (ν * (ξ * exp (-((1 - 2 * η - ν) * ξ * j))) + r * W) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have ht20 : 0 ≤ t2 := by rw [ht2]; positivity
  have hz0 : 0 < z := by rw [hz]; exact exp_pos _
  have hz1 : z ≤ 1 := by rw [hz, exp_le_one_iff]; linarith only [hx0]
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  have hq0 : 0 ≤ q := (abs_nonneg _).trans hqs
  -- the drift part
  have hWxσ : W * x * σ ≤ 1.016 * t2 * j := by
    have h1 : W * x * σ ≤ W * x * (1.016 * j / D) := mul_le_mul_of_nonneg_left hσ (mul_nonneg hW0 hx0)
    have h2 : W * x * (1.016 * j / D) = 1.016 * t2 * j * (W * j) := by rw [ht2, hx]; field_simp
    have h3 : 1.016 * t2 * j * (W * j) ≤ 1.016 * t2 * j * 1 :=
      mul_le_mul_of_nonneg_left hWm (by positivity)
    linarith only [h1, h2, h3]
  have T1 : W * |z * (qsv * x * σ) * g| ≤ 1.016 * (q * t2) * (j * b) := by
    have e1 : W * |z * (qsv * x * σ) * g| = z * |qsv| * ((W * x * σ) * |g|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hz0, abs_of_nonneg hx0, abs_of_nonneg hσ0]; ring
    have h1 : z * |qsv| ≤ 1 * q := mul_le_mul hz1 hqs (abs_nonneg _) zero_le_one
    have h2 : (W * x * σ) * |g| ≤ 1.016 * t2 * j * b :=
      mul_le_mul hWxσ hb (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) (by linarith only [hq0])
    rw [e1]
    linarith only [h3]
  -- the drift remainder
  have T2 : W * |(ζ - z * (1 + qsv * x * σ)) * g| ≤ ξ * (cc + 0.1901 * η ^ 2) * b := by
    have hze : z * exp (x * η) = exp (-((1 - η) * x)) := by
      rw [hz, ← exp_add]; congr 1; ring
    have h1 : W * |ζ - z * (1 + qsv * x * σ)| ≤ ξ * (cc + 0.1901 * η ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hdr1 hW0
      have e2 : W * (z * (x * cc + x ^ 2 * η ^ 2 * exp (x * η) / 2))
          = W * x * (z * cc + η ^ 2 / 2 * (x * (z * exp (x * η)))) := by ring
      rw [e2, hze] at h2
      have h3 : z * cc + η ^ 2 / 2 * (x * exp (-((1 - η) * x))) ≤ cc + 0.1901 * η ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_right hz1 hc0
        have h5 := mul_le_mul_of_nonneg_left (mul_exp_neg_le (y := x) hη)
          (show (0 : ℝ) ≤ η ^ 2 / 2 by positivity)
        linarith only [h4, h5]
      exact h2.trans (mul_le_mul hWx h3 (by positivity) hξ0)
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul h1 hb (abs_nonneg _) (by positivity)
  -- the change of the bracket
  have T3 : W * |ζ * A * (E - 1)|
      ≤ 4 / 3 * 1.001 * (ν * (ξ * exp (-((1 - 2 * η - ν) * ξ * j))) + r * W) := by
    have hζ : ζ ≤ z * exp (2 * (x * η)) := by
      have hu : 0 ≤ x * η := mul_nonneg hx0 hη0
      have h1 : ζ ≤ z + z * (x * η * exp (x * η)) := by
        have := (le_abs_self _).trans hdr2; linarith only [this]
      have h2 : 1 + x * η * exp (x * η) ≤ exp (2 * (x * η)) := by
        have h3 := Real.add_one_le_exp (x * η)
        have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (x * η)).le
        have h5 : exp (2 * (x * η)) = exp (x * η) * exp (x * η) := by rw [← exp_add]; congr 1; ring
        linarith only [h3, h4, h5, hu]
      have h6 := mul_le_mul_of_nonneg_left h2 hz0.le
      linarith only [h1, h6]
    have hE1 : |E - 1| ≤ (x * ν + r) * (1.001 * exp (x * ν)) := by
      rw [hE]
      refine (Covariance.cc_exp_sub_one e).trans (mul_le_mul he ?_ (exp_pos _).le (by positivity))
      calc exp |e| ≤ exp (x * ν + r) := exp_le_exp.2 he
        _ = exp r * exp (x * ν) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (exp_pos _).le
    obtain ⟨F, hF⟩ : ∃ F, F = exp (-((1 - 2 * η - ν) * ξ * j)) := ⟨_, rfl⟩
    have hF0 : 0 < F := by rw [hF]; exact exp_pos _
    have hF1 : F ≤ 1 := by
      rw [hF, exp_le_one_iff]
      have := mul_nonneg (mul_nonneg hl hξ0) hj0
      linarith only [this]
    have hexp : z * exp (2 * (x * η)) * exp (x * ν) = F := by
      rw [hz, hF, ← exp_add, ← exp_add, hx]; congr 1; ring
    rw [← hF]
    have h1 : ζ * A * |E - 1| ≤ z * exp (2 * (x * η)) * (4 / 3) * ((x * ν + r) * (1.001 * exp (x * ν))) :=
      mul_le_mul (mul_le_mul hζ hA hA0 (by positivity)) hE1 (abs_nonneg _) (by positivity)
    have e1 : z * exp (2 * (x * η)) * (4 / 3) * ((x * ν + r) * (1.001 * exp (x * ν)))
        = 4 / 3 * 1.001 * ((x * ν + r) * F) := by rw [← hexp]; ring
    rw [abs_mul, abs_mul, abs_of_nonneg hζ0, abs_of_nonneg hA0]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans_eq e1) hW0
    have h3 := mul_le_mul_of_nonneg_right hWx (mul_nonneg hν0 hF0.le)
    have h4 := mul_le_mul_of_nonneg_left hF1 (mul_nonneg hr0 hW0)
    have e2 : W * (4 / 3 * 1.001 * ((x * ν + r) * F))
        = 4 / 3 * 1.001 * (W * x * (ν * F) + r * W * F) := by ring
    linarith only [h2, h3, h4, e2]
  have hid : ζ * (A * E - 1) - z * g = z * (qsv * x * σ) * g + (ζ - z * (1 + qsv * x * σ)) * g
      + ζ * A * (E - 1) := by rw [hg]; ring
  rw [hid]
  have htri := mul_le_mul_of_nonneg_left ((abs_add_le (z * (qsv * x * σ) * g
    + (ζ - z * (1 + qsv * x * σ)) * g) (ζ * A * (E - 1))).trans
      (add_le_add (abs_add_le _ _) le_rfl)) hW0
  linarith only [htri, T1, T2, T3]

/-! ## The sum -/

section process

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) (hB : IsUnit B.det)
  (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
  (t : ℕ) (ht : 1 ≤ t) (hτd : Coefficient.tau3 B t ≤ ((k + 3 : ℕ) : ℝ) / 8)

include hd hp2 ht hτd in
private theorem bi_facts :
    0 < Coefficient.tau3 B t ∧ 0 < Rqc.PowerSums.κ (k + 3) (Setting.stepC B)
      ∧ 0 ≤ Rqc.PowerSums.ε (Setting.stepC B) ∧ 0 ≤ Coefficient.qq (Setting.stepC B)
      ∧ Coefficient.qq (Setting.stepC B) ≤ Rqc.PowerSums.ε (Setting.stepC B)
      ∧ Rqc.PowerSums.κ (k + 3) (Setting.stepC B) ≤ 1.004 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 128
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / 128
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ≤ 1 / 8
      ∧ Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2 * Real.log ((k + 3 : ℕ) : ℝ) ≤ 1 / 8 * 0.1732868
      ∧ 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) := by
  set c := Setting.stepC B with hc
  have hκ0 : 0 < Rqc.PowerSums.κ (k + 3) c := Rqc.PowerSums.κ_pos (by omega) c hp2
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hτ0 : 0 < Coefficient.tau3 B t := by
    show 0 < Rqc.PowerSums.κ (k + 3) c * t
    exact mul_pos hκ0 (by linarith only [htR])
  have hdR : (16 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by linarith only [hdR]
  have hξ : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hd0]; linarith only [hτd]
  have h2 : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2
      = Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) := by ring
  have h3 : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / 128 := by
    rw [div_le_iff₀ hd0]
    calc Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ≤ 1 / 8 := hξ
      _ ≤ 1 / 128 * ((k + 3 : ℕ) : ℝ) := by linarith only [hdR]
  have hlog0 : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) := Real.log_nonneg (by linarith only [hdR])
  have h4 : Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) ^ 2 * Real.log ((k + 3 : ℕ) : ℝ)
      = Coefficient.tau3 B t / ((k + 3 : ℕ) : ℝ) * (Real.log ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) := by
    ring
  have hL := bi_logd_div hdR
  have hL0 : 0 ≤ Real.log ((k + 3 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) := by positivity
  refine ⟨hτ0, hκ0, Rqc.PowerSums.eps_nonneg c, div_nonneg (abs_nonneg _) hp2.le,
    (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le c), PowerSums.κ_le_eps hd c,
    h2 ▸ h3, h3, hξ, ?_, hlog0⟩
  rw [h4]
  exact mul_le_mul hξ hL hL0 (by norm_num)

include htr hd hε hp2 ht hτd

theorem bulk_gamma :
    ∑ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
        * |OneStep.zeta B m ^ t * gammaP B t m
            - Covariance.zB (k + 3) (Coefficient.tau3 B t) m * gammaB (k + 3) (Coefficient.tau3 B t) m|
      ≤ Coefficient.tau3 B t * Coefficient.qq (Setting.stepC B) / ((k + 3 : ℕ) : ℝ) ^ 2
          * (0.508 + 2.354 * Real.log ((k + 3 : ℕ) : ℝ) + 0.508 * Coefficient.tau3 B t)
        + 1.735 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 := by
  obtain ⟨hτ0, -, hε0, hq0, hqε, -, ht2, -, hξ8, htl, hlog0⟩ := bi_facts B hd hp2 t ht hτd
  set c := Setting.stepC B with hc
  set τ := Coefficient.tau3 B t with hτdef
  set ε := Rqc.PowerSums.ε c with hεdef
  set q := Coefficient.qq c with hqdef
  set D : ℝ := ((k + 3 : ℕ) : ℝ) with hDdef
  have hD16 : (16 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith only [hD16]
  obtain ⟨hc0, hcle⟩ := cE_le hd c hε
  obtain ⟨hη0, hηle, hη1⟩ := etab_le hd c hε hp2
  set cc := cE (k + 3) c with hccdef
  set η := etab (k + 3) c with hηdef
  obtain ⟨hηsq, hη2⟩ := bi_eta_sq hε0 hε hη0 hηle
  have he2 : ε ^ 2 ≤ 1 / 1089 := by nlinarith only [hε, hε0]
  have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
  set ν : ℝ := 1.037 * ε ^ 2 with hν
  set r : ℝ := τ / D ^ 2 * (1.002 * q + 0.008 * ε ^ 2) with hrdef
  have hν0 : 0 ≤ ν := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hl : 0.93444 ≤ 1 - 2 * η - ν := by linarith only [hη2, he2, hν]
  have hsmall : exp r ≤ 1.001 := by
    apply bi_exp_small hr0
    have h : 1.002 * q + 0.008 * ε ^ 2 ≤ 0.0304 := by linarith only [hqε, hε, he2]
    linarith only [hrdef, mul_le_mul ht2 h (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 128)]
  have hθB0 : 0 ≤ Covariance.thetaB (k + 3) τ := (exp_pos _).le
  have hθB1 : Covariance.thetaB (k + 3) τ ≤ 1 := by
    unfold Covariance.thetaB; rw [exp_le_one_iff]
    have : 0 ≤ τ / D ^ 2 := by positivity
    rw [neg_div]; linarith only [this]
  -- one value of `m`
  have hterm : ∀ m ∈ Icc 3 (k + 3), Covariance.Wm (k + 3) m
        * |OneStep.zeta B m ^ t * gammaP B t m - Covariance.zB (k + 3) τ m * gammaB (k + 3) τ m|
      ≤ 1.016 * (q * (τ / D ^ 2)) * (((m : ℝ) - 1) * bG (k + 3) τ m)
        + τ / D * (cc + 0.1901 * η ^ 2) * bG (k + 3) τ m
        + 4 / 3 * 1.001 * (ν * (τ / D * exp (-((1 - 2 * η - ν) * (τ / D) * ((m : ℝ) - 1))))
          + r * Covariance.Wm (k + 3) m) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm1
    obtain ⟨hP, hz, hb⟩ := Covariance.P3_theta B htr hd hε hp2 t m hm1 hm2
    obtain ⟨hW0, -, hWx, hWm⟩ := Wm_facts (k + 3) m (by omega) hm2 τ hτ0.le
    obtain ⟨hσ0, -, hσ⟩ := sig_bounds (k + 3) m hd (by omega) hm2
    obtain ⟨hd1, hd2⟩ := drift B htr hd hε hp2 t m (by omega) hm2
    have hθ0 : 0 < Covariance.thetaP B m := div_pos hP hz
    set e : ℝ := (t : ℝ) * Real.log (Covariance.thetaP B m) - (-τ / D ^ 2) with hedef
    have he : |e| ≤ xm (k + 3) τ m * ν + r := by
      have e1 : e = t * Real.log (Covariance.Psi B m / OneStep.zeta B m) + τ / D ^ 2 := by
        rw [hedef, Covariance.thetaP]; ring
      rw [e1]
      exact hb
    have hρ0 : 0 ≤ rho1 m := by
      unfold rho1
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hmR]) (by linarith only [hmR]))
    have hρ : rho1 m ≤ 4 / 3 := by
      unfold rho1
      have h2 : 0 < (m : ℝ) * ((m : ℝ) - 2) := by nlinarith only [hmR]
      rw [div_le_iff₀ h2]
      nlinarith only [mul_nonneg (sub_nonneg.2 hmR) (show (0 : ℝ) ≤ (m : ℝ) + 1 by linarith only [hmR])]
    have hA : rho1 m * Covariance.thetaB (k + 3) τ ≤ 4 / 3 := by
      have := mul_le_mul hρ hθB1 hθB0 (by norm_num); linarith only [this]
    have hγ : gammaP B t m = rho1 m * Covariance.thetaB (k + 3) τ * exp e - 1 := by
      unfold gammaP
      rw [bi_pow_eq hθ0 t (-τ / D ^ 2), Covariance.thetaB, mul_assoc]
    rw [hγ]
    exact bulk_point (D := D) (x := xm (k + 3) τ m) (σ := sig (k + 3) m) (qsv := qs c) hD0 (by positivity)
      (by rw [div_div, sq]) (by linarith only [hmR]) (by unfold xm; rw [← hDdef]; ring)
      (by unfold Covariance.zB xm; congr 1; ring) hW0 hWx hWm hσ hσ0 hd1 hd2 (pow_nonneg hz.le t) rfl
      (gammaB_bound (k + 3) τ hτ0.le m hm1) (mul_nonneg hρ0 hθB0) hA rfl he hr0 hsmall (abs_qs c).le
      hc0 hη0 hη1 hν0 (by linarith only [hl])
  refine (Finset.sum_le_sum hterm).trans ?_
  -- the four sums
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := mul_le_mul_of_nonneg_left (sum_mul_bG (d := k + 3) (by omega) hτ0.le)
    (show 0 ≤ 1.016 * (q * (τ / D ^ 2)) by positivity)
  have s2 : τ / D * (cc + 0.1901 * η ^ 2) * ∑ m ∈ Icc 3 (k + 3), bG (k + 3) τ m ≤ 0.2533 * ε ^ 2 := by
    have h1 : cc + 0.1901 * η ^ 2 ≤ 2.31507 * ε ^ 2 := by linarith only [hcle, hηsq, hε2]
    have h2 : ∑ m ∈ Icc 3 (k + 3), bG (k + 3) τ m ≤ 7 / 8 :=
      (sum_bG (d := k + 3) (by omega) hτ0.le).trans (by linarith only [hξ8])
    have h3 := mul_le_mul hξ8 h1 (by positivity) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ τ / D * (cc + 0.1901 * η ^ 2) by positivity)
    linarith only [h3, h4, hε2]
  have s3 : τ / D * ∑ m ∈ Icc 3 (k + 3), exp (-((1 - 2 * η - ν) * (τ / D) * ((m : ℝ) - 1)))
      ≤ 1 / 0.93444 := by
    have hl0 : 0 < 1 - 2 * η - ν := by linarith only [hl]
    have h := bi_shift_le (a := 3) (d := k + 3) (by omega) (by omega)
      (fun y => exp (-((1 - 2 * η - ν) * (τ / D) * y))) (fun j => (exp_pos _).le)
    exact ((mul_le_mul_of_nonneg_left h (by positivity)).trans
      (sum_S1 (by positivity) hl0 (k + 3 - 1))).trans (one_div_le_one_div_of_le (by norm_num) hl)
  have s4 := mul_le_mul_of_nonneg_left (sum_Wm_le_log (k + 3) (by omega)) hr0
  have s3' := mul_le_mul_of_nonneg_left s3 hν0
  -- evaluate
  have n3 : ν * (1 / 0.93444) ≤ 1.1098 * ε ^ 2 := by
    rw [hν]; linarith only [hε2]
  have n4 : r * Real.log D ≤ 1.002 * (q * (τ / D ^ 2) * Real.log D) + 0.0002 * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left htl (show 0 ≤ 0.008 * ε ^ 2 by positivity)
    have h2 : r * Real.log D = 1.002 * (q * (τ / D ^ 2) * Real.log D)
        + 0.008 * ε ^ 2 * (τ / D ^ 2 * Real.log D) := by rw [hrdef]; ring
    linarith only [h1, h2, hε2]
  have hX : 0 ≤ q * (τ / D ^ 2) * Real.log D := by positivity
  have e2 : τ * q / D ^ 2 * (0.508 + 2.354 * Real.log D + 0.508 * τ)
      = 0.508 * (q * (τ / D ^ 2)) + 2.354 * (q * (τ / D ^ 2) * Real.log D)
        + 0.508 * (q * (τ / D ^ 2) * τ) := by ring
  have e1 : 1.016 * (q * (τ / D ^ 2)) * (Real.log ((k + 3 : ℕ) : ℝ) + 1 / 2 + τ / 2)
      = 1.016 * (q * (τ / D ^ 2) * Real.log D) + 0.508 * (q * (τ / D ^ 2))
        + 0.508 * (q * (τ / D ^ 2) * τ) := by rw [← hDdef]; ring
  rw [e1] at s1
  rw [e2]
  linarith only [s1, s2, s3', s4, n3, n4, hX, hε2]

end process
end FirstOrderTerm
