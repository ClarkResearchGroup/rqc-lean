import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import RqcLean.Analysis.Harmonic
import RqcLean.Analysis.Monotone

/-!
# The exponential kernel of the entropy-walk Euler–Maclaurin argument

The real-variable objects behind `EulerMaclaurin.EDbound` (`ExactEntropy/EulerMaclaurin.lean`),
built on the generic Euler–Maclaurin formula `Rqc.EulerMaclaurin.euler_maclaurin_eq/bound`:

* `H d = Σ_{i=1}^d 1/i` (harmonic number), with `H_succ`, `H_one`, `H_two`, `H_three`, `H_le_one_add_log`, `H_mono`, `H_add_le`,
  `sum_inv_add` (`Σ_{p<K} 1/(p+a+1) = H (K+a) − H a`) and `sum_inv_add_two` (`a = 1`); the proofs are the generic
  harmonic-sum lemmas of `RqcLean/Analysis/Harmonic`;
* `g`, `Φ`, `Γ`, `φ`, `sum_weights`, `Φ_pred`, `Φ_eq`, `Γ_eq`: the exact finite identities (1)–(4)
  for the kernel `g(τ,u) = (e^{−τu} − 1)/u` and `φ(x) = x/(1 − e^{−x})`;
* `phi_tail`: `|φ(x) − 1 − x/2 − x²/12| ≤ (4/3)x⁴/720` for all `x > 0`
  (elementary monotonicity argument, no Bernoulli numbers);
* `contDiff_g`, `iteratedDeriv_g_zero`, `iteratedDeriv_four_g_bound`, `integral_abs_g4_le`: `g` is entire,
  `g^{(k)}(0) = (−τ)^{k+1}/(k+1)`, and `|g⁗(u)| ≤ τ⁵/5` for `u > 0`.
-/

open Real Finset MeasureTheory

noncomputable section

namespace EulerMaclaurin

/-- The harmonic number `H_d = Σ_{i=1}^d 1/i`. -/
def H (d : ℕ) : ℝ := ∑ i ∈ Icc 1 d, (1 : ℝ) / i

/-- `g(u) = (e^{−τu} − 1)/u`, extended by `g(0) = −τ` (entire function). -/
def g (τ u : ℝ) : ℝ := if u = 0 then -τ else (exp (-τ * u) - 1) / u

/-- `Φ_N = Σ_{i=1}^N r^i / i`. -/
def Φ (r : ℝ) (N : ℕ) : ℝ := ∑ i ∈ Icc 1 N, r ^ i / i

/-- `Γ_N = Σ_{i=1}^N r^i`. -/
def Γ (r : ℝ) (N : ℕ) : ℝ := ∑ i ∈ Icc 1 N, r ^ i

/-- `φ(x) = x/(1 − e^{−x})`. -/
def φ (x : ℝ) : ℝ := x / (1 - exp (-x))

lemma g_of_ne {τ u : ℝ} (hu : u ≠ 0) : g τ u = (exp (-τ * u) - 1) / u := by
  simp [g, hu]

lemma g_zero (τ : ℝ) : g τ 0 = -τ := by simp [g]

/-- Identity (1): `Σ_{j=1}^{d−1} ((d−j)/j) r^j = d Φ_{d−1} − Γ_{d−1}`. -/
lemma sum_weights (r : ℝ) (d : ℕ) :
    ∑ j ∈ Icc 1 (d - 1), ((d : ℝ) - j) / j * r ^ j = d * Φ r (d - 1) - Γ r (d - 1) := by
  unfold Φ Γ
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  field_simp

/-- Identity (2): `Φ_{d−1} = Φ_d − r^d/d`. -/
lemma Φ_pred (r : ℝ) (d : ℕ) (hd : 1 ≤ d) : Φ r (d - 1) = Φ r d - r ^ d / d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Φ]
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  ring

/-- Identity (3): with `r = e^{−τ/d}`, `Φ_d = H_d + (1/d) Σ_{i=1}^d g(i/d)`
(termwise `r^i/i = 1/i + g(i/d)/d`). -/
lemma Φ_eq (τ : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    Φ (exp (-τ / d)) d = H d + (1 / d) * ∑ i ∈ Icc 1 d, g τ (i / d) := by
  unfold Φ H
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hid : (i : ℝ) / d ≠ 0 := div_ne_zero hi0 hd0
  rw [g_of_ne hid]
  have : exp (-τ / d) ^ i = exp (-τ * (i / d)) := by
    rw [← exp_nat_mul]; congr 1; ring
  rw [this]
  field_simp
  ring

lemma Γ_add_one (r : ℝ) (N : ℕ) : Γ r N + 1 = ∑ i ∈ range (N + 1), r ^ i := by
  induction N with
  | zero => simp [Γ]
  | succ k ih =>
    unfold Γ at *
    rw [sum_Icc_succ_top (by omega), sum_range_succ, ← ih]
    ring

/-- Identity (4): `Γ_{d−1}/d = −1/d + (1 − e^{−τ}) φ(τ/d)/τ` (geometric sum). -/
lemma Γ_eq (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) :
    Γ (exp (-τ / d)) (d - 1) / d = -1 / d + (1 - exp (-τ)) * φ (τ / d) / τ := by
  have hdpos : (0 : ℝ) < d := by positivity
  set r := exp (-τ / d) with hr
  have hr1 : r ≠ 1 := by
    rw [hr, Ne, exp_eq_one_iff]
    have : τ / d ≠ 0 := by positivity
    rw [neg_div]; exact neg_ne_zero.mpr this
  have hrd : r ^ d = exp (-τ) := by
    rw [hr, ← exp_nat_mul]; congr 1; field_simp
  have hG : Γ r (d - 1) = (r ^ d - 1) / (r - 1) - 1 := by
    have := Γ_add_one r (d - 1)
    rw [Nat.sub_add_cancel hd, geom_sum_eq hr1] at this
    linarith
  have hφ : φ (τ / d) = (τ / d) / (1 - r) := by
    rw [φ, hr, neg_div]
  rw [hG, hφ, hrd]
  field_simp
  ring

/-! ## Stage 3: the tail of the Bernoulli series of `φ(x) = x/(1 − e^{−x})` (step (5))

Elementary route (no Bernoulli numbers): with `t = x/2`, `S(t) = e^t − e^{−t}`, `C(t) = e^t + e^{−t}`,
`φ(x) − 1 − x/2 − x²/12 = −F(t)/S(t)` where `F(t) = (1 + t²/3) S(t) − t C(t)`, and
`0 ≤ F(t) ≤ (4/135) t⁴ S(t)` for all `t ≥ 0` by four monotonicity steps.  This gives the paper's
bound `(4/3) x⁴/720` for *all* `x > 0`, not only `x ≤ π`. -/

/-- `S(t) = e^t − e^{−t} = 2 sinh t`. -/
def S (t : ℝ) : ℝ := exp t - exp (-t)
/-- `C(t) = e^t + e^{−t} = 2 cosh t`. -/
def C (t : ℝ) : ℝ := exp t + exp (-t)

lemma hasDerivAt_expneg (t : ℝ) : HasDerivAt (fun x => exp (-x)) (-exp (-t)) t := by
  have := (hasDerivAt_neg' (x := t)).exp
  simpa using this

lemma hasDerivAt_S (t : ℝ) : HasDerivAt S (C t) t := by
  unfold S C
  exact ((hasDerivAt_exp t).sub (hasDerivAt_expneg t)).congr_deriv (by ring)

lemma hasDerivAt_C (t : ℝ) : HasDerivAt C (S t) t := by
  unfold S C
  exact ((hasDerivAt_exp t).add (hasDerivAt_expneg t)).congr_deriv (by ring)

lemma S_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S t := by
  unfold S
  have : exp (-t) ≤ exp t := exp_le_exp.mpr (by linarith)
  linarith

lemma S_pos {t : ℝ} (ht : 0 < t) : 0 < S t := by
  unfold S
  have : exp (-t) < exp t := exp_lt_exp.mpr (by linarith)
  linarith

/-- `A(t) = t C(t) − S(t)` (`= 2(t cosh t − sinh t)`). -/
def A (t : ℝ) : ℝ := t * C t - S t

lemma hasDerivAt_A (t : ℝ) : HasDerivAt A (t * S t) t := by
  unfold A
  exact (((hasDerivAt_id t).mul (hasDerivAt_C t)).sub (hasDerivAt_S t)).congr_deriv (by simp)

lemma A_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A t :=
  Rqc.nonneg_of_deriv_nonneg hasDerivAt_A (by simp [A, S, C]) (fun x hx => mul_nonneg hx (S_nonneg hx)) ht

/-- `F(t) = (1 + t²/3) S(t) − t C(t)`. -/
def F (t : ℝ) : ℝ := (1 + t ^ 2 / 3) * S t - t * C t

lemma hasDerivAt_F (t : ℝ) : HasDerivAt F (t / 3 * A t) t := by
  unfold F
  have h := (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 3)).mul
    (hasDerivAt_S t)).sub ((hasDerivAt_id t).mul (hasDerivAt_C t))
  refine h.congr_deriv ?_
  simp only [A, id, Pi.add_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

lemma F_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F t :=
  Rqc.nonneg_of_deriv_nonneg hasDerivAt_F (by simp [F, S, C])
    (fun x hx => mul_nonneg (by linarith) (A_nonneg hx)) ht

/-- `Q(t) = (16/135) t² S + (4/135) t³ C − (t/3) C + (1/3) S`, so that `G' = t Q`. -/
def Q (t : ℝ) : ℝ := 16 / 135 * t ^ 2 * S t + 4 / 135 * t ^ 3 * C t - t / 3 * C t + 1 / 3 * S t

lemma hasDerivAt_Q (t : ℝ) :
    HasDerivAt Q (t / 135 * (28 * A t + 15 * S t + 4 * t ^ 2 * S t)) t := by
  unfold Q
  have h := (((((hasDerivAt_pow 2 t).const_mul (16 / 135 : ℝ)).mul (hasDerivAt_S t)).add
    (((hasDerivAt_pow 3 t).const_mul (4 / 135 : ℝ)).mul (hasDerivAt_C t))).sub
    (((hasDerivAt_id t).div_const 3).mul (hasDerivAt_C t))).add
    ((hasDerivAt_S t).const_mul (1 / 3 : ℝ))
  refine h.congr_deriv ?_
  simp only [A, id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

lemma Q_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Q t :=
  Rqc.nonneg_of_deriv_nonneg hasDerivAt_Q (by simp [Q, S, C]) (fun x hx => by
    have h1 := A_nonneg hx
    have h2 := S_nonneg hx
    have h3 : 0 ≤ 4 * x ^ 2 * S x := by positivity
    apply mul_nonneg (by linarith)
    linarith) ht

/-- `G(t) = (4/135) t⁴ S(t) − F(t)`. -/
def G (t : ℝ) : ℝ := 4 / 135 * t ^ 4 * S t - F t

lemma hasDerivAt_G (t : ℝ) : HasDerivAt G (t * Q t) t := by
  unfold G
  have h := (((hasDerivAt_pow 4 t).const_mul (4 / 135 : ℝ)).mul (hasDerivAt_S t)).sub
    (hasDerivAt_F t)
  refine h.congr_deriv ?_
  simp only [Q, A, Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

lemma G_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G t :=
  Rqc.nonneg_of_deriv_nonneg hasDerivAt_G (by simp [G, F, S, C])
    (fun x hx => mul_nonneg hx (Q_nonneg hx)) ht

/-- Step (5) of the proof of Theorem EDbound: `|φ(x) − 1 − x/2 − x²/12| ≤ (4/3) x⁴/720`.
Proved here for every `x > 0` (the paper assumes `x ≤ π`). -/
theorem phi_tail (x : ℝ) (hx : 0 < x) :
    |φ x - 1 - x / 2 - x ^ 2 / 12| ≤ 4 / 3 * x ^ 4 / 720 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by ring⟩
  have ht : 0 < t := by linarith
  have hS := S_pos ht
  have hee : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have hnx : exp (-(2 * t)) = exp (-t) * exp (-t) := by rw [← exp_add]; congr 1; ring
  have h1 : 1 - exp (-(2 * t)) = exp (-t) * S t := by
    rw [hnx, S]; linear_combination -hee
  have hφ : φ (2 * t) = 2 * t * exp t / S t := by
    rw [φ, h1, div_eq_div_iff (by positivity) hS.ne']
    linear_combination -(2 * t * S t) * hee
  have key : φ (2 * t) - 1 - 2 * t / 2 - (2 * t) ^ 2 / 12 = -F t / S t := by
    rw [hφ, div_sub' hS.ne', div_sub' hS.ne', div_sub' hS.ne']
    congr 1
    unfold F S C
    ring
  rw [key, abs_div, abs_neg, abs_of_nonneg (F_nonneg ht.le), abs_of_pos hS, div_le_iff₀ hS]
  have := G_nonneg ht.le
  unfold G at this
  nlinarith

/-! ## Stage 2: `g` is entire, its first four derivatives, and `|g⁗(u)| ≤ τ⁵/5` for `u > 0`

`g(u) = Σ_{n≥0} (−τ)^{n+1} u^n/(n+1)!`; this power series gives `ContDiff ℝ ω g` and the values
`g^{(k)}(0) = (−τ)^{k+1}/(k+1)`.  Away from `0`,
`g^{(k)}(u) = (−1)^k k! [e^{−τu} Σ_{m≤k} (τu)^m/m! − 1] / u^{k+1}`. -/

/-- Taylor coefficients of `g` at `0`. -/
def gcoef (τ : ℝ) (n : ℕ) : ℝ := (-τ) ^ (n + 1) / (n + 1).factorial

lemma hasSum_exp_series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_g (τ y : ℝ) : HasSum (fun n : ℕ => gcoef τ n * y ^ n) (g τ y) := by
  by_cases hy : y = 0
  · subst hy
    rw [g_zero]
    have : HasSum (fun n : ℕ => gcoef τ n * (0 : ℝ) ^ n) (gcoef τ 0 * (0 : ℝ) ^ 0) :=
      hasSum_single 0 (fun n hn => by simp [zero_pow hn])
    simpa [gcoef] using this
  · rw [g_of_ne hy]
    have h1 := hasSum_exp_series (-τ * y)
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    have h3 := h2.div_const y
    convert h3 using 1
    funext n
    simp only [gcoef]
    field_simp
    ring

lemma gseries_radius (τ : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ (gcoef τ)).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  simp only [FormalMultilinearSeries.ofScalars_norm]
  have hs := (Real.summable_pow_div_factorial (|τ| * r)).mul_left |τ|
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have h1 : ‖gcoef τ n‖ * (r : ℝ) ^ n = |τ| * (|τ| * r) ^ n / (n + 1).factorial := by
    rw [gcoef, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, Nat.abs_cast, pow_succ, mul_pow]
    ring
  rw [h1, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg τ)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

/-- `g` is given by its Taylor series on all of `ℝ`. -/
lemma hasFPowerSeries_g (τ : ℝ) :
    HasFPowerSeriesOnBall (g τ) (FormalMultilinearSeries.ofScalars ℝ (gcoef τ)) 0 ⊤ where
  r_le := by rw [gseries_radius]
  r_pos := ENNReal.zero_lt_top
  hasSum := fun {y} _ => by
    rw [zero_add]
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hasSum_g τ y

/-- `g` is `C^∞` (indeed analytic) on `ℝ`. -/
lemma contDiff_g (τ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (g τ) := by
  have h := (hasFPowerSeries_g τ).analyticOnNhd
  rw [Metric.eball_top] at h
  exact h.contDiff

lemma hasDerivAt_iteratedDeriv_g (τ : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (iteratedDeriv k (g τ)) (iteratedDeriv (k + 1) (g τ) u) u := by
  have h := ((contDiff_g τ (n := ((k + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv' k) u
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

lemma continuous_iteratedDeriv_g (τ : ℝ) (k : ℕ) : Continuous (iteratedDeriv k (g τ)) :=
  (contDiff_g τ (n := (k : WithTop ℕ∞))).continuous_iteratedDeriv' k

/-- `g^{(k)}(0) = (−τ)^{k+1}/(k+1)`. -/
lemma iteratedDeriv_g_zero (τ : ℝ) (k : ℕ) :
    iteratedDeriv k (g τ) 0 = (-τ) ^ (k + 1) / (k + 1) := by
  have h := (hasFPowerSeries_g τ).factorial_smul 1 k
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, FormalMultilinearSeries.ofScalars_apply_eq, one_pow,
    smul_eq_mul, mul_one, nsmul_eq_mul, gcoef, Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `g'(u)` for `u ≠ 0`. -/
def g1 (τ u : ℝ) : ℝ := (1 - exp (-τ * u) * (1 + τ * u)) / u ^ 2
/-- `g''(u)` for `u ≠ 0`. -/
def g2 (τ u : ℝ) : ℝ := 2 * (exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2) - 1) / u ^ 3
/-- `g'''(u)` for `u ≠ 0`. -/
def g3 (τ u : ℝ) : ℝ :=
  -6 * (exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2 + (τ * u) ^ 3 / 6) - 1) / u ^ 4
/-- `g⁗(u)` for `u ≠ 0`. -/
def g4 (τ u : ℝ) : ℝ :=
  24 * (exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2 + (τ * u) ^ 3 / 6 + (τ * u) ^ 4 / 24) - 1)
    / u ^ 5

lemma hasDerivAt_E (τ u : ℝ) : HasDerivAt (fun u => exp (-τ * u)) (-τ * exp (-τ * u)) u := by
  have := ((hasDerivAt_id u).const_mul (-τ)).exp
  simpa [mul_comm] using this

lemma hasDerivAt_g0 (τ : ℝ) {u : ℝ} (hu : u ≠ 0) : HasDerivAt (g τ) (g1 τ u) u := by
  have h : HasDerivAt (fun u => (exp (-τ * u) - 1) / u) (g1 τ u) u := by
    refine (((hasDerivAt_E τ u).sub_const 1).div (hasDerivAt_id u) hu).congr_deriv ?_
    simp only [g1, id]
    field_simp
    ring
  exact h.congr_of_eventuallyEq ((eventually_ne_nhds hu).mono (fun v hv => g_of_ne hv))

lemma hasDerivAt_g1 (τ : ℝ) {u : ℝ} (hu : u ≠ 0) : HasDerivAt (g1 τ) (g2 τ u) u := by
  unfold g1 g2
  have hN : HasDerivAt (fun u => 1 - exp (-τ * u) * (1 + τ * u))
      (-(-τ * exp (-τ * u) * (1 + τ * u) + exp (-τ * u) * τ)) u := by
    have := ((hasDerivAt_E τ u).mul ((hasDerivAt_id u).const_mul τ |>.const_add 1)).const_sub 1
    exact this.congr_deriv (by simp only [id]; ring)
  refine (hN.div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  field_simp
  ring

lemma hasDerivAt_g2 (τ : ℝ) {u : ℝ} (hu : u ≠ 0) : HasDerivAt (g2 τ) (g3 τ u) u := by
  unfold g2 g3
  have hP : HasDerivAt (fun u => 1 + τ * u + (τ * u) ^ 2 / 2) (τ + 2 * (τ * u) * τ / 2) u := by
    have := (((hasDerivAt_id u).const_mul τ).const_add 1).add
      ((((hasDerivAt_id u).const_mul τ).pow 2).div_const 2)
    exact this.congr_deriv (by simp only [id, Nat.cast_ofNat]; ring)
  have hN : HasDerivAt (fun u => 2 * (exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2) - 1))
      (2 * (-τ * exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2)
        + exp (-τ * u) * (τ + 2 * (τ * u) * τ / 2))) u :=
    (((hasDerivAt_E τ u).mul hP).sub_const 1).const_mul 2
  refine (hN.div (hasDerivAt_pow 3 u) (pow_ne_zero 3 hu)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  field_simp
  ring

lemma hasDerivAt_g3 (τ : ℝ) {u : ℝ} (hu : u ≠ 0) : HasDerivAt (g3 τ) (g4 τ u) u := by
  unfold g3 g4
  have hP : HasDerivAt (fun u => 1 + τ * u + (τ * u) ^ 2 / 2 + (τ * u) ^ 3 / 6)
      (τ + 2 * (τ * u) * τ / 2 + 3 * (τ * u) ^ 2 * τ / 6) u := by
    have := ((((hasDerivAt_id u).const_mul τ).const_add 1).add
      ((((hasDerivAt_id u).const_mul τ).pow 2).div_const 2)).add
      ((((hasDerivAt_id u).const_mul τ).pow 3).div_const 6)
    exact this.congr_deriv (by simp only [id, Nat.cast_ofNat]; ring)
  have hN : HasDerivAt
      (fun u => -6 * (exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2 + (τ * u) ^ 3 / 6) - 1))
      (-6 * (-τ * exp (-τ * u) * (1 + τ * u + (τ * u) ^ 2 / 2 + (τ * u) ^ 3 / 6)
        + exp (-τ * u) * (τ + 2 * (τ * u) * τ / 2 + 3 * (τ * u) ^ 2 * τ / 6))) u :=
    (((hasDerivAt_E τ u).mul hP).sub_const 1).const_mul (-6)
  refine (hN.div (hasDerivAt_pow 4 u) (pow_ne_zero 4 hu)).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  field_simp
  ring

lemma iteratedDeriv_one_g (τ : ℝ) {u : ℝ} (hu : u ≠ 0) : iteratedDeriv 1 (g τ) u = g1 τ u := by
  rw [iteratedDeriv_one]; exact (hasDerivAt_g0 τ hu).deriv

lemma iteratedDeriv_two_g (τ : ℝ) {u : ℝ} (hu : u ≠ 0) : iteratedDeriv 2 (g τ) u = g2 τ u := by
  rw [iteratedDeriv_succ]
  have : iteratedDeriv 1 (g τ) =ᶠ[nhds u] g1 τ :=
    (eventually_ne_nhds hu).mono (fun v hv => iteratedDeriv_one_g τ hv)
  rw [this.deriv_eq]; exact (hasDerivAt_g1 τ hu).deriv

lemma iteratedDeriv_three_g (τ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    iteratedDeriv 3 (g τ) u = g3 τ u := by
  rw [iteratedDeriv_succ]
  have : iteratedDeriv 2 (g τ) =ᶠ[nhds u] g2 τ :=
    (eventually_ne_nhds hu).mono (fun v hv => iteratedDeriv_two_g τ hv)
  rw [this.deriv_eq]; exact (hasDerivAt_g2 τ hu).deriv

lemma iteratedDeriv_four_g (τ : ℝ) {u : ℝ} (hu : u ≠ 0) :
    iteratedDeriv 4 (g τ) u = g4 τ u := by
  rw [iteratedDeriv_succ]
  have : iteratedDeriv 3 (g τ) =ᶠ[nhds u] g3 τ :=
    (eventually_ne_nhds hu).mono (fun v hv => iteratedDeriv_three_g τ hv)
  rw [this.deriv_eq]; exact (hasDerivAt_g3 τ hu).deriv

/-- `R(s) = 1 − e^{−s}(1 + s + s²/2 + s³/6 + s⁴/24)`; `R'(s) = e^{−s} s⁴/24`. -/
def R (s : ℝ) : ℝ := 1 - exp (-s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)

lemma hasDerivAt_R (s : ℝ) : HasDerivAt R (exp (-s) * s ^ 4 / 24) s := by
  unfold R
  have hP : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)
      (1 + s + s ^ 2 / 2 + s ^ 3 / 6) s := by
    have := ((((hasDerivAt_id s).const_add 1).add ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 4 s).div_const 24)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine (((hasDerivAt_expneg s).mul hP).const_sub 1).congr_deriv ?_
  ring

lemma R_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ R s :=
  Rqc.nonneg_of_deriv_nonneg hasDerivAt_R (by simp [R]) (fun x _ => by positivity) hs

lemma R_le {s : ℝ} (hs : 0 ≤ s) : R s ≤ s ^ 5 / 120 := by
  have h : ∀ x, HasDerivAt (fun s : ℝ => s ^ 5 / 120 - R s)
      (x ^ 4 / 24 * (1 - exp (-x))) x := fun x => by
    refine (((hasDerivAt_pow 5 x).div_const 120).sub (hasDerivAt_R x)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have := Rqc.nonneg_of_deriv_nonneg h (by simp [R]) (fun x hx => by
    have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have : 0 ≤ x ^ 4 / 24 := by positivity
    nlinarith) hs
  linarith

/-- Step (6) of the proof of Theorem EDbound: `|g⁗(u)| ≤ τ⁵/5` (here for every `u > 0`, `τ > 0`). -/
theorem g4_bound (τ : ℝ) (hτ : 0 < τ) {u : ℝ} (hu : 0 < u) : |g4 τ u| ≤ τ ^ 5 / 5 := by
  have hR : g4 τ u = -24 * R (τ * u) / u ^ 5 := by unfold g4 R; ring_nf
  have hu5 : 0 < u ^ 5 := by positivity
  rw [hR, abs_div, abs_of_pos hu5, abs_mul, abs_of_nonneg (R_nonneg (by positivity)),
    div_le_iff₀ hu5]
  have h1 := R_le (s := τ * u) (by positivity)
  have h2 : |(-24 : ℝ)| = 24 := by norm_num
  rw [h2]
  have : (τ * u) ^ 5 = τ ^ 5 * u ^ 5 := mul_pow τ u 5
  nlinarith

/-- The bound on the fourth derivative of `g` itself, on `(0, 1]` (in fact on `(0,∞)`). -/
theorem iteratedDeriv_four_g_bound (τ : ℝ) (hτ : 0 < τ) {u : ℝ} (hu : 0 < u) :
    |iteratedDeriv 4 (g τ) u| ≤ τ ^ 5 / 5 := by
  rw [iteratedDeriv_four_g τ hu.ne']
  exact g4_bound τ hτ hu
lemma g_one (τ : ℝ) : g τ 1 = exp (-τ) - 1 := by rw [g_of_ne one_ne_zero]; simp

/-- `∫_0^1 |g⁗| ≤ τ⁵/5`. -/
lemma integral_abs_g4_le (τ : ℝ) (hτ : 0 < τ) :
    ∫ x in (0 : ℝ)..1, |iteratedDeriv 4 (g τ) x| ≤ τ ^ 5 / 5 := by
  have hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 (g τ) x| ≤ τ ^ 5 / 5 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0, iteratedDeriv_g_zero, abs_div, abs_pow, abs_neg, abs_of_pos hτ]
      norm_num
    · exact iteratedDeriv_four_g_bound τ hτ h0
  have := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_iteratedDeriv_g τ 4).intervalIntegrable 0 1).abs
    (intervalIntegrable_const (μ := volume) (c := τ ^ 5 / 5)) hb
  simpa using this

/-- The harmonic numbers satisfy `H (n+1) = H n + 1/(n+1)`. -/
theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast; ring

theorem H_one : H 1 = 1 := by simp [H]

theorem H_two : H 2 = 3 / 2 := by
  have h := H_succ 1
  rw [H_one] at h; norm_num at h; linarith

theorem H_three : H 3 = 11 / 6 := by
  have h := H_succ 2
  rw [H_two] at h; norm_num at h; linarith

/-- `H_d ≤ 1 + log d`. -/
theorem H_le_one_add_log (d : ℕ) : H d ≤ 1 + Real.log d := Rqc.sum_Icc_inv_le_one_add_log d

/-- `H_N ≤ H_{N+j}`. -/
theorem H_mono (N j : ℕ) : H N ≤ H (N + j) := Rqc.sum_Icc_inv_mono N j

/-- `H_{N+j} ≤ H_N + j/(N+1)`. -/
theorem H_add_le (N j : ℕ) : H (N + j) ≤ H N + (j : ℝ) / ((N : ℝ) + 1) := Rqc.sum_Icc_inv_add_le N j

/-- `Σ_{p<K} 1/(p+a+1) = H_{K+a} − H_a`. -/
theorem sum_inv_add (K a : ℕ) : ∑ p : Fin K, 1 / ((p : ℝ) + a + 1) = H (K + a) - H a :=
  Rqc.sum_fin_inv_add K a

/-- `Σ_{j<k} 1/(j+2) = H_{k+1} − 1`. -/
theorem sum_inv_add_two (k : ℕ) :
    ∑ j : Fin k, 1 / ((j : ℝ) + 2) = H (k + 1) - 1 := by
  have h := sum_inv_add k 1
  rw [H_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring_nf

end EulerMaclaurin

end
