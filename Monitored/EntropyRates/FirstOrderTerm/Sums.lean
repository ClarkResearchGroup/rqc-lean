import EntropyRates.FirstOrderTerm.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import RqcLean.Analysis.Harmonic
import RqcLean.Analysis.Monotone
import RqcLean.Analysis.Sums
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# Elementary sums and the first-order identity of the mean

For `ξ, λ > 0`, `N ∈ ℕ`:
(S1) `ξΣ_{j=1}^N e^{−λξj} ≤ 1/λ`; (S2) `ξ²Σ j e^{−λξj} ≤ 1/λ²`; (S3) `Σ_{j=2}^{d−1} 1/j ≤ log d`
(`sum_S1`, `sum_S2`, `sum_S3`; (S3) is `Rqc.sum_Ioc_inv_le_log`, the tail of the harmonic series.)
Weights: `W_m ≤ 1/(m−1)`, `W_m x_m ≤ ξ`, `W_m(m−1) ≤ 1` (`Wm_facts`), `Σ_{m=3}^d W_m ≤ log d` (`sum_Wm_le_log`).
`Phi_q_identity`: `Σ_{m=2}^d W_m z_m x_m σ_m = (τ/d²)Σ_{j=1}^{d−1}(d−j)(dj−2)/(d²−4)e^{−τj/d}`.
Template for (S1), (S2): `Rqc.sum_exp_neg_le`.
-/

open Real Finset

noncomputable section

namespace FirstOrderTerm

/-! ## Helper lemmas -/

/-- reordering a sum along the bijection `m ↦ m − 1` from `Icc p b` to `Icc q (b-1)`
(`p = q + 1`, `b ≥ 1`). -/
private theorem rate3_shift_sum {p q b : ℕ} (hpq : p = q + 1) (hb : 1 ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Icc p b, f (m - 1) = ∑ j ∈ Icc q (b - 1), f j := by
  subst hpq
  apply Finset.sum_bij' (fun m (_ : m ∈ Icc (q + 1) b) => m - 1)
    (fun j (_ : j ∈ Icc q (b - 1)) => j + 1)
  · intro m hm; simp only [mem_Icc] at hm ⊢; omega
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro m hm; simp only [mem_Icc] at hm; omega
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro m _; rfl

/-- `sinh x ≥ x` for `x ≥ 0` unfolded: `b ≤ e^{b/2} − e^{−b/2}`. -/
private theorem rate3_sinh_ge (b : ℝ) (hb : 0 ≤ b) : b ≤ exp (b / 2) - exp (-(b / 2)) := by
  have h := Real.self_le_sinh_iff.2 (show (0:ℝ) ≤ b / 2 by linarith)
  have h2 := Real.sinh_eq (b / 2)
  linarith

/-- `b² e^{−b} ≤ (1 − e^{−b})²` for `b > 0` (from `b ≤ 2 sinh(b/2)`). -/
private theorem rate3_sq_mul_exp_le_one (b : ℝ) (hb : 0 < b) :
    b ^ 2 * exp (-b) ≤ (1 - exp (-b)) ^ 2 := by
  set E := exp (b / 2) - exp (-(b / 2)) with hEdef
  have hs : b ≤ E := rate3_sinh_ge b hb.le
  have hsq : b ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hb.le hs 2
  have e1 : exp (b / 2) * exp (b / 2) = exp b := by
    rw [← exp_add, show b / 2 + b / 2 = b by ring]
  have e2 : exp (-(b / 2)) * exp (-(b / 2)) = exp (-b) := by
    rw [← exp_add, show -(b / 2) + -(b / 2) = -b by ring]
  have e3 : exp (b / 2) * exp (-(b / 2)) = 1 := by
    rw [← exp_add, show b / 2 + -(b / 2) = 0 by ring, exp_zero]
  have hEE : E ^ 2 = exp b - 2 + exp (-b) := by
    have hexpand : E ^ 2 = exp (b / 2) * exp (b / 2) - 2 * (exp (b / 2) * exp (-(b / 2)))
        + exp (-(b / 2)) * exp (-(b / 2)) := by rw [hEdef]; ring
    rw [hexpand, e1, e2, e3]; ring
  have key : b ^ 2 ≤ exp b - 2 + exp (-b) := hEE ▸ hsq
  have hcomb : exp b * exp (-b) = 1 := by rw [← exp_add]; simp
  have expand : (exp b - 2 + exp (-b)) * exp (-b) = 1 - 2 * exp (-b) + exp (-b) ^ 2 := by
    have e : (exp b - 2 + exp (-b)) * exp (-b)
        = exp b * exp (-b) - 2 * exp (-b) + exp (-b) * exp (-b) := by ring
    rw [e, hcomb]; ring
  calc b ^ 2 * exp (-b) ≤ (exp b - 2 + exp (-b)) * exp (-b) :=
        mul_le_mul_of_nonneg_right key (exp_pos _).le
    _ = 1 - 2 * exp (-b) + exp (-b) ^ 2 := expand
    _ = (1 - exp (-b)) ^ 2 := by ring

/-- `(1−x)² Σ_{j=1}^N j xʲ = x − (N+1)x^{N+1} + N x^{N+2}` (finite geometric-derivative sum). -/
private theorem rate3_sum_j_pow_identity (x : ℝ) (N : ℕ) :
    (1 - x) ^ 2 * ∑ j ∈ Icc 1 N, (j : ℝ) * x ^ j
      = x - ((N : ℝ) + 1) * x ^ (N + 1) + (N : ℝ) * x ^ (N + 2) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- `Σ_{j=1}^N j xʲ ≤ x/(1−x)²` for `0 < x < 1`. -/
private theorem rate3_sum_j_pow_le (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ∑ j ∈ Icc 1 N, (j : ℝ) * x ^ j ≤ x / (1 - x) ^ 2 := by
  have hid := rate3_sum_j_pow_identity x N
  have hpow : (0:ℝ) < x ^ (N + 1) := pow_pos hx0 _
  have hNx : (N:ℝ) * x ≤ (N:ℝ) + 1 := by
    have h : (N:ℝ) * x ≤ (N:ℝ) * 1 := mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg N)
    rw [mul_one] at h; linarith
  have hle : x - ((N:ℝ) + 1) * x ^ (N + 1) + (N:ℝ) * x ^ (N + 2) ≤ x := by
    have e : (N:ℝ) * x ^ (N + 2) = (N:ℝ) * x * x ^ (N + 1) := by rw [pow_succ]; ring
    have step : (N:ℝ) * x * x ^ (N + 1) ≤ ((N:ℝ) + 1) * x ^ (N + 1) :=
      mul_le_mul_of_nonneg_right hNx hpow.le
    linarith [e, step]
  have hfinal : (∑ j ∈ Icc 1 N, (j:ℝ) * x ^ j) * (1 - x) ^ 2 ≤ x := by
    rw [mul_comm]; linarith [hid, hle]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (1 - x) ^ 2)]
  exact hfinal

/-! ## The elementary sums -/

theorem sum_S1 {ξ l : ℝ} (hξ : 0 < ξ) (hl : 0 < l) (N : ℕ) :
    ξ * ∑ j ∈ Icc 1 N, exp (-(l * ξ * j)) ≤ 1 / l := by
  have hb : 0 < l * ξ := mul_pos hl hξ
  have h := Rqc.sum_exp_neg_le (l * ξ) hb N
  calc ξ * ∑ j ∈ Icc 1 N, exp (-(l * ξ * (j:ℝ)))
      ≤ ξ * (1 / (l * ξ)) := mul_le_mul_of_nonneg_left h hξ.le
    _ = 1 / l := by field_simp

theorem sum_S2 {ξ l : ℝ} (hξ : 0 < ξ) (hl : 0 < l) (N : ℕ) :
    ξ ^ 2 * ∑ j ∈ Icc 1 N, (j : ℝ) * exp (-(l * ξ * j)) ≤ 1 / l ^ 2 := by
  set b := l * ξ with hbdef
  have hb : 0 < b := mul_pos hl hξ
  set x := exp (-b) with hxdef
  have hx0 : 0 < x := exp_pos _
  have hx1 : x < 1 := by rw [hxdef, exp_lt_one_iff]; linarith
  have heq : ∀ j : ℕ, exp (-(l * ξ * (j:ℝ))) = x ^ j := by
    intro j
    rw [hxdef, ← Real.exp_nat_mul]
    congr 1
    rw [← hbdef]; ring
  have hsum_eq : ∑ j ∈ Icc 1 N, (j:ℝ) * exp (-(l * ξ * (j:ℝ)))
      = ∑ j ∈ Icc 1 N, (j:ℝ) * x ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [heq]
  rw [hsum_eq]
  have hSle := rate3_sum_j_pow_le x hx0 hx1 N
  have hkey : b ^ 2 * x ≤ (1 - x) ^ 2 := by rw [hxdef]; exact rate3_sq_mul_exp_le_one b hb
  have hb2 : (0:ℝ) < b ^ 2 := by positivity
  have h1x2 : (0:ℝ) < (1 - x) ^ 2 := by positivity
  have hfrac : x / (1 - x) ^ 2 ≤ 1 / b ^ 2 := by
    rw [div_le_div_iff₀ h1x2 hb2]
    nlinarith [hkey]
  calc ξ ^ 2 * ∑ j ∈ Icc 1 N, (j:ℝ) * x ^ j
      ≤ ξ ^ 2 * (x / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left hSle (by positivity)
    _ ≤ ξ ^ 2 * (1 / b ^ 2) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = 1 / l ^ 2 := by rw [hbdef]; field_simp

theorem sum_S3 (d : ℕ) (hd : 2 ≤ d) : ∑ j ∈ Icc 2 (d - 1), (1 : ℝ) / j ≤ Real.log d := by
  have h := Rqc.sum_Ioc_inv_le_log (k := 1) (m := d - 1) le_rfl (by omega)
  have hI : Icc 2 (d - 1) = Ioc 1 (d - 1) := by
    ext j; simp only [mem_Icc, mem_Ioc]; omega
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hd1d : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  rw [hI]
  simp only [Nat.cast_one, Real.log_one, sub_zero] at h
  exact h.trans (Real.log_le_log hd1 hd1d)

theorem Wm_facts (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) :
    0 ≤ Covariance.Wm d m ∧ Covariance.Wm d m ≤ 1 / ((m : ℝ) - 1) ∧ Covariance.Wm d m * xm d τ m ≤ τ / d
      ∧ Covariance.Wm d m * ((m : ℝ) - 1) ≤ 1 := by
  have hm2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmd' : (m:ℝ) ≤ (d:ℝ) := by exact_mod_cast hmd
  have hm1pos : (0:ℝ) < (m:ℝ) - 1 := by linarith
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hnum_nonneg : (0:ℝ) ≤ (d:ℝ) - m + 1 := by linarith
  have hW_eq : Covariance.Wm d m = ((d:ℝ) - m + 1) / ((d:ℝ) * ((m:ℝ) - 1)) := rfl
  have hW4 : Covariance.Wm d m * ((m:ℝ) - 1) = ((d:ℝ) - m + 1) / d := by
    rw [hW_eq]; field_simp
  have hW2 : Covariance.Wm d m ≤ 1 / ((m:ℝ) - 1) := by
    rw [hW_eq, div_le_div_iff₀ (mul_pos hdpos hm1pos) hm1pos]
    nlinarith
  have hW3eq : Covariance.Wm d m * xm d τ m = τ * (((d:ℝ) - m + 1) / d) / d := by
    rw [hW_eq]; unfold xm; field_simp
  refine ⟨div_nonneg hnum_nonneg (mul_pos hdpos hm1pos).le, hW2, ?_, ?_⟩
  · rw [hW3eq]
    have h5 : ((d:ℝ) - m + 1) / d ≤ 1 := by rw [div_le_one hdpos]; linarith
    have h6 : τ * (((d:ℝ) - m + 1) / d) ≤ τ * 1 := mul_le_mul_of_nonneg_left h5 hτ
    rw [mul_one] at h6
    exact div_le_div_of_nonneg_right h6 hdpos.le
  · rw [hW4, div_le_one hdpos]; linarith

theorem sum_Wm_le_log (d : ℕ) (hd : 3 ≤ d) : ∑ m ∈ Icc 3 d, Covariance.Wm d m ≤ Real.log d := by
  have hdR : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hterm : ∀ m ∈ Icc 3 d, Covariance.Wm d m = (fun j : ℕ => (1:ℝ) / (j:ℝ) - 1 / (d:ℝ)) (m - 1) := by
    intro m hm
    simp only [mem_Icc] at hm
    have hm3 : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
    have hm1 : 1 ≤ m := by omega
    have hcast : ((m - 1 : ℕ):ℝ) = (m:ℝ) - 1 := by
      rw [Nat.cast_sub hm1]; norm_num
    have hm1pos : (0:ℝ) < (m:ℝ) - 1 := by linarith
    show Covariance.Wm d m = (1:ℝ) / ((m-1:ℕ):ℝ) - 1 / (d:ℝ)
    rw [hcast]
    unfold Covariance.Wm
    field_simp [hm1pos.ne', hdR.ne']
    ring
  rw [Finset.sum_congr rfl hterm,
      rate3_shift_sum (p := 3) (q := 2) (by norm_num) (by omega : 1 ≤ d)
        (fun j : ℕ => (1:ℝ) / (j:ℝ) - 1 / (d:ℝ))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  have hcardeq : (d - 1 + 1 - 2 : ℕ) = d - 2 := by omega
  rw [hcardeq]
  have hcardR : ((d - 2 : ℕ) : ℝ) = (d:ℝ) - 2 := by
    have h2 : (2:ℕ) ≤ d := by omega
    rw [Nat.cast_sub h2]; norm_num
  rw [nsmul_eq_mul, hcardR]
  have hS3 := sum_S3 d (by omega)
  have hnn : (0:ℝ) ≤ ((d:ℝ) - 2) / d := by
    apply div_nonneg _ hdR.le
    linarith
  have hh : ((d:ℝ) - 2) * (1/(d:ℝ)) = ((d:ℝ) - 2) / d := by ring
  rw [hh]
  linarith [hS3, hnn]

/-- the `q_s`-part of the mean channel is `Φ`'s bulk term (reindex `j = m − 1`) -/
theorem Phi_q_identity (d : ℕ) (hd : 3 ≤ d) (τ : ℝ) :
    ∑ m ∈ Icc 2 d, Covariance.Wm d m * Covariance.zB d τ m * xm d τ m * sig d m
      = τ / (d : ℝ) ^ 2 * ∑ j ∈ Icc 1 (d - 1),
          ((d : ℝ) - j) * (((d : ℝ) * j - 2) / ((d : ℝ) ^ 2 - 4)) * exp (-τ * j / d) := by
  have hdR : (0:ℝ) < (d:ℝ) := by
    have : (0:ℕ) < d := by omega
    exact_mod_cast this
  have hd24 : (0:ℝ) < (d:ℝ) ^ 2 - 4 := by
    have : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have hterm : ∀ m ∈ Icc 2 d, Covariance.Wm d m * Covariance.zB d τ m * xm d τ m * sig d m
      = (fun j : ℕ => τ / (d:ℝ)^2 * (((d:ℝ) - j) * (((d:ℝ) * j - 2) / ((d:ℝ)^2 - 4))
          * exp (-τ * j / d))) (m - 1) := by
    intro m hm
    simp only [mem_Icc] at hm
    have hm2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
    have hm1pos : (0:ℝ) < (m:ℝ) - 1 := by linarith
    have hcast : ((m - 1 : ℕ):ℝ) = (m:ℝ) - 1 := by
      have h1m : 1 ≤ m := by omega
      rw [Nat.cast_sub h1m]; norm_num
    simp only
    rw [hcast]
    unfold Covariance.Wm Covariance.zB xm sig
    field_simp [hdR.ne', hm1pos.ne', hd24.ne']
    ring
  rw [Finset.sum_congr rfl hterm,
      rate3_shift_sum (p := 2) (q := 1) (by norm_num) (by omega : 1 ≤ d)
        (fun j : ℕ => τ / (d:ℝ)^2 * (((d:ℝ) - j) * (((d:ℝ) * j - 2) / ((d:ℝ)^2 - 4))
          * exp (-τ * j / d)))]
  rw [← Finset.mul_sum]

end FirstOrderTerm
