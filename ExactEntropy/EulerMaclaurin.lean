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

/-!
# Theorem EDbound: the Euler–Maclaurin expansion of `EDEM(τ,d)`

For `τ > 0`, `d ≥ 1`, with `H_d = Σ_{i=1}^d 1/i`,

  `EDEM(τ,d) = H_d − 1 + τ(d−1)/(2d²) − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) e^{−τ j/d}`,

the main theorem `EDbound` states `|EDEM(τ,d) − D(τ) − δD(τ)/d²| ≤ K(τ)/d⁴` with

  `D(τ)  = −∫_0^1 g − 1 + (1 − e^{−τ})/τ`   (`g(u) = (e^{−τu} − 1)/u`; classically
           `∫_0^1 g = −(γ + log τ + E₁(τ))`, which is *not* proved here),
  `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24`,
  `K(τ)  = (1/720)[|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + τ⁵/5 + (4/3)(1 − e^{−τ})τ³]`.

The file follows the paper's proof:
* Stage 1 (`EDEM_exact`): the exact finite identities (1)–(4).
* Stage 2 (`contDiff_g`, `iteratedDeriv_g_zero`, `iteratedDeriv_four_g_bound`): `g` is entire
  (via its power series), `g^{(k)}(0) = (−τ)^{k+1}/(k+1)`, explicit `g', g'', g''', g⁗` away from
  `0`, and `|g⁗(u)| ≤ τ⁵/5` for `u > 0`.
* Stage 3 (`phi_tail`): `|φ(x) − 1 − x/2 − x²/12| ≤ (4/3)x⁴/720` for `φ(x) = x/(1 − e^{−x})`,
  proved for **all** `x > 0` by an elementary monotonicity argument (no Bernoulli numbers).
* Stage 4 (`euler_maclaurin_eq`, `euler_maclaurin_bound`): the Euler–Maclaurin formula with two
  Bernoulli terms on `[0,1]` with `n` subintervals and remainder `≤ (1/720) n⁻⁴ ∫_0^1 |f⁗|`.
* Stage 5 (`EDbound`): assembly.

Two remarks on the paper's statement: the hypothesis `d ≥ τ/π` is not needed (Stage 3 holds for
all `x > 0`), and `d = 1` is allowed.  All results are sorry-free; `#print axioms EDbound` gives
`[propext, Classical.choice, Quot.sound]`.
-/

open Real Finset MeasureTheory

noncomputable section

namespace EulerMaclaurin

/-- The harmonic number `H_d = Σ_{i=1}^d 1/i`. -/
def H (d : ℕ) : ℝ := ∑ i ∈ Icc 1 d, (1 : ℝ) / i

/-- `EDEM(τ,d) = H_d − 1 + τ(d−1)/(2d²) − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) e^{−τ j/d}`. -/
def EDEM (τ : ℝ) (d : ℕ) : ℝ :=
  H d - 1 + τ * (d - 1) / (2 * d ^ 2)
    - (1 / d) * ∑ j ∈ Icc 1 (d - 1), ((d : ℝ) - j) / j * exp (-τ * j / d)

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
  have hj0 : (j : ℝ) ≠ 0 := by positivity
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
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdpos : (0 : ℝ) < d := by positivity
  set r := exp (-τ / d) with hr
  have hr1 : r ≠ 1 := by
    rw [hr, Ne, exp_eq_one_iff]
    have : τ / d ≠ 0 := by positivity
    rw [neg_div]; exact neg_ne_zero.mpr this
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hr1'' : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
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

/-- The exact formula for `EDEM` after cancelling `H_d` (the display before (5) in the proof of
Theorem EDbound):
`EDEM = −1 + τ(d−1)/(2d²) − (1/d) Σ_{i=1}^d g(i/d) + e^{−τ}/d + (−1/d + (1 − e^{−τ}) φ(τ/d)/τ)`. -/
theorem EDEM_exact (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) :
    EDEM τ d = -1 + τ * (d - 1) / (2 * d ^ 2) - (1 / d) * ∑ i ∈ Icc 1 d, g τ (i / d)
      + exp (-τ) / d + (-1 / d + (1 - exp (-τ)) * φ (τ / d) / τ) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hexp : ∀ j : ℕ, exp (-τ * j / d) = exp (-τ / d) ^ j := fun j => by
    rw [← exp_nat_mul]; congr 1; ring
  have hrd : exp (-τ / d) ^ d = exp (-τ) := by
    rw [← exp_nat_mul]; congr 1; field_simp
  unfold EDEM
  rw [sum_congr rfl (fun j _ => by rw [hexp j]), sum_weights, Φ_pred _ _ hd, Φ_eq τ d hd, hrd,
    ← Γ_eq τ d hτ hd]
  field_simp
  ring

/-! ## Stage 3: the tail of the Bernoulli series of `φ(x) = x/(1 − e^{−x})` (step (5))

Elementary route (no Bernoulli numbers): with `t = x/2`, `S(t) = e^t − e^{−t}`, `C(t) = e^t + e^{−t}`,
`φ(x) − 1 − x/2 − x²/12 = −F(t)/S(t)` where `F(t) = (1 + t²/3) S(t) − t C(t)`, and
`0 ≤ F(t) ≤ (4/135) t⁴ S(t)` for all `t ≥ 0` by four monotonicity steps.  This gives the paper's
bound `(4/3) x⁴/720` for *all* `x > 0`, not only `x ≤ π`. -/

/-- If `f(0) = 0` and `f' ≥ 0` on `[0,∞)` then `f ≥ 0` on `[0,∞)`. -/
lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      exact hf' x (le_of_lt hx)
  have := hmono (le_refl (0:ℝ)) ht ht
  rwa [h0] at this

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

lemma C_pos (t : ℝ) : 0 < C t := by unfold C; positivity

/-- `A(t) = t C(t) − S(t)` (`= 2(t cosh t − sinh t)`). -/
def A (t : ℝ) : ℝ := t * C t - S t

lemma hasDerivAt_A (t : ℝ) : HasDerivAt A (t * S t) t := by
  unfold A
  exact (((hasDerivAt_id t).mul (hasDerivAt_C t)).sub (hasDerivAt_S t)).congr_deriv (by simp)

lemma A_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ A t :=
  nonneg_of_deriv_nonneg hasDerivAt_A (by simp [A, S, C]) (fun x hx => mul_nonneg hx (S_nonneg hx)) ht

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
  nonneg_of_deriv_nonneg hasDerivAt_F (by simp [F, S, C])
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
  nonneg_of_deriv_nonneg hasDerivAt_Q (by simp [Q, S, C]) (fun x hx => by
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
  nonneg_of_deriv_nonneg hasDerivAt_G (by simp [G, F, S, C])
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
  nonneg_of_deriv_nonneg hasDerivAt_R (by simp [R]) (fun x _ => by positivity) hs

lemma R_le {s : ℝ} (hs : 0 ≤ s) : R s ≤ s ^ 5 / 120 := by
  have h : ∀ x, HasDerivAt (fun s : ℝ => s ^ 5 / 120 - R s)
      (x ^ 4 / 24 * (1 - exp (-x))) x := fun x => by
    refine (((hasDerivAt_pow 5 x).div_const 120).sub (hasDerivAt_R x)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have := nonneg_of_deriv_nonneg h (by simp [R]) (fun x hx => by
    have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have : 0 ≤ x ^ 4 / 24 := by positivity
    nlinarith) hs
  linarith

/-- Step (6) of the proof of Theorem EDbound: `|g⁗(u)| ≤ τ⁵/5` (here for every `u > 0`, `τ > 0`). -/
theorem g4_bound (τ : ℝ) (hτ : 0 < τ) {u : ℝ} (hu : 0 < u) : |g4 τ u| ≤ τ ^ 5 / 5 := by
  have hR : g4 τ u = -24 * R (τ * u) / u ^ 5 := by unfold g4 R; ring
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

/-! ## Stage 4: the Euler–Maclaurin formula with two Bernoulli terms on `[0,1]`

For `f ∈ C⁴[0,1]` and `n ≥ 1`,
`(1/n) Σ_{i=1}^n f(i/n) = ∫_0^1 f + (f(1) − f(0))/(2n) + (f'(1) − f'(0))/(12n²)
    − (f'''(1) − f'''(0))/(720 n⁴) + R`,  `|R| ≤ (1/720) n⁻⁴ ∫_0^1 |f⁗|`.

Proof: on each `[i/n, (i+1)/n]` the function
`Φ = f·hP₁ − f'·h²P₂ + f''·h³P₃ − f'''·h⁴P₄` (with `P_k(s) = B_k(s)/k!` evaluated at `s = nx − i`,
`h = 1/n`) has derivative `f − h⁴ f⁗ P₄`, so one application of the fundamental theorem of
calculus per subinterval gives the identity; summing telescopes.  The bound uses
`|P₄(s)| ≤ |B₄|/4! = 1/720` on `[0,1]`. -/

/-- `P₁(s) = B₁(s) = s − 1/2`. -/
def P1 (s : ℝ) : ℝ := s - 1 / 2
/-- `P₂(s) = B₂(s)/2! = (s² − s + 1/6)/2`. -/
def P2 (s : ℝ) : ℝ := (s ^ 2 - s + 1 / 6) / 2
/-- `P₃(s) = B₃(s)/3! = (s³ − 3s²/2 + s/2)/6`. -/
def P3 (s : ℝ) : ℝ := (s ^ 3 - 3 / 2 * s ^ 2 + s / 2) / 6
/-- `P₄(s) = B₄(s)/4! = (s⁴ − 2s³ + s² − 1/30)/24`. -/
def P4 (s : ℝ) : ℝ := (s ^ 4 - 2 * s ^ 3 + s ^ 2 - 1 / 30) / 24

lemma hasDerivAt_P1 (s : ℝ) : HasDerivAt P1 1 s := by
  unfold P1; exact (hasDerivAt_id s).sub_const (1 / 2)

lemma hasDerivAt_P2 (s : ℝ) : HasDerivAt P2 (P1 s) s := by
  unfold P2 P1
  have := (((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).add_const (1 / 6)).div_const 2
  exact this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma hasDerivAt_P3 (s : ℝ) : HasDerivAt P3 (P2 s) s := by
  unfold P3 P2
  have := (((hasDerivAt_pow 3 s).sub ((hasDerivAt_pow 2 s).const_mul (3 / 2))).add
    ((hasDerivAt_id s).div_const 2)).div_const 6
  exact this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma hasDerivAt_P4 (s : ℝ) : HasDerivAt P4 (P3 s) s := by
  unfold P4 P3
  have := ((((hasDerivAt_pow 4 s).sub ((hasDerivAt_pow 3 s).const_mul 2)).add
    (hasDerivAt_pow 2 s)).sub_const (1 / 30)).div_const 24
  exact this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma P1_zero : P1 0 = -1 / 2 := by norm_num [P1]
lemma P1_one : P1 1 = 1 / 2 := by norm_num [P1]
lemma P2_zero : P2 0 = 1 / 12 := by norm_num [P2]
lemma P2_one : P2 1 = 1 / 12 := by norm_num [P2]
lemma P3_zero : P3 0 = 0 := by norm_num [P3]
lemma P3_one : P3 1 = 0 := by norm_num [P3]
lemma P4_zero : P4 0 = -1 / 720 := by norm_num [P4]
lemma P4_one : P4 1 = -1 / 720 := by norm_num [P4]

/-- `|B₄(s)|/4! ≤ |B₄|/4! = 1/720` on `[0,1]` (since `B₄(s) = s²(1−s)² − 1/30`). -/
lemma abs_P4_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |P4 s| ≤ 1 / 720 := by
  unfold P4
  have hp : 0 ≤ s * (1 - s) := mul_nonneg h0 (by linarith)
  have hp' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hsq : (s * (1 - s)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hid : s ^ 4 - 2 * s ^ 3 + s ^ 2 = (s * (1 - s)) ^ 2 := by ring
  rw [hid, abs_le]
  constructor <;> nlinarith [sq_nonneg (s * (1 - s))]

/-- The nodes `i/n`. -/
def nd (n i : ℕ) : ℝ := (i : ℝ) / n

lemma nd_zero (n : ℕ) : nd n 0 = 0 := by simp [nd]
lemma nd_self {n : ℕ} (hn : 1 ≤ n) : nd n n = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [nd, this]

/-- The function whose derivative is `f − h⁴ f⁗ P₄(nx − i)` on the `i`-th subinterval. -/
def Φaux (f f1 f2 f3 : ℝ → ℝ) (n i : ℕ) (x : ℝ) : ℝ :=
  f x * (1 / n * P1 (n * x - i)) - f1 x * ((1 / n) ^ 2 * P2 (n * x - i))
    + f2 x * ((1 / n) ^ 3 * P3 (n * x - i)) - f3 x * ((1 / n) ^ 4 * P4 (n * x - i))

section EM

variable {f f1 f2 f3 f4 : ℝ → ℝ} {n : ℕ}
  (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f1 x) x)
  (hf1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f1 (f2 x) x)
  (hf2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f2 (f3 x) x)
  (hf3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f3 (f4 x) x)
  (hf4 : ContinuousOn f4 (Set.Icc 0 1))

include hf hf1 hf2 hf3 in
lemma hasDerivAt_Φaux (hn : (n : ℝ) ≠ 0) (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (Φaux f f1 f2 f3 n i) (f x - (1 / n) ^ 4 * (f4 x * P4 (n * x - i))) x := by
  have haff : HasDerivAt (fun x : ℝ => (n : ℝ) * x - i) n x :=
    (((hasDerivAt_id x).const_mul (n : ℝ)).sub_const (i : ℝ)).congr_deriv (mul_one _)
  have h1 := ((hasDerivAt_P1 _).comp x haff).const_mul (1 / (n : ℝ))
  have h2 := ((hasDerivAt_P2 _).comp x haff).const_mul ((1 / (n : ℝ)) ^ 2)
  have h3 := ((hasDerivAt_P3 _).comp x haff).const_mul ((1 / (n : ℝ)) ^ 3)
  have h4 := ((hasDerivAt_P4 _).comp x haff).const_mul ((1 / (n : ℝ)) ^ 4)
  have := ((((hf x hx).mul h1).sub ((hf1 x hx).mul h2)).add ((hf2 x hx).mul h3)).sub
    ((hf3 x hx).mul h4)
  unfold Φaux
  refine this.congr_deriv ?_
  simp only [Function.comp_def]
  field_simp
  ring

lemma continuous_P4_affine (n i : ℕ) : Continuous (fun x : ℝ => P4 (n * x - i)) := by
  unfold P4; fun_prop

include hf hf1 hf2 hf3 hf4 in
/-- The Euler–Maclaurin identity on one subinterval `[i/n, (i+1)/n]`. -/
lemma em_interval (hn : 1 ≤ n) {i : ℕ} (hi : i < n) :
    ∫ x in nd n i..nd n (i + 1), f x
      = 1 / n * (f (nd n i) + f (nd n (i + 1))) / 2
        - (1 / n) ^ 2 * (f1 (nd n (i + 1)) - f1 (nd n i)) / 12
        + (1 / n) ^ 4 * (f3 (nd n (i + 1)) - f3 (nd n i)) / 720
        + (1 / n) ^ 4 * ∫ x in nd n i..nd n (i + 1), f4 x * P4 (n * x - i) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hab : nd n i ≤ nd n (i + 1) := by
    unfold nd; push_cast
    apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have ha0 : 0 ≤ nd n i := by unfold nd; positivity
  have hb1 : nd n (i + 1) ≤ 1 := by
    unfold nd; rw [div_le_one hnpos]; exact_mod_cast hi
  have hsub : Set.uIcc (nd n i) (nd n (i + 1)) ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha0 hb1
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable f volume (nd n i) (nd n (i + 1)) :=
    (hfc.mono hsub).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => f4 x * P4 (n * x - i)) volume (nd n i) (nd n (i + 1)) :=
    ((hf4.mul (continuous_P4_affine n i).continuousOn).mono hsub).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Φaux f f1 f2 f3 n i) (f' := fun x => f x - (1 / n) ^ 4 * (f4 x * P4 (n * x - i)))
    (fun x hx => hasDerivAt_Φaux hf hf1 hf2 hf3 hn0 i (hsub hx)) (hint1.sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC
  have hb' : (n : ℝ) * nd n (i + 1) - i = 1 := by unfold nd; push_cast; field_simp; ring
  have ha' : (n : ℝ) * nd n i - i = 0 := by unfold nd; field_simp; ring
  have hΦb : Φaux f f1 f2 f3 n i (nd n (i + 1))
      = f (nd n (i + 1)) * (1 / n * (1 / 2)) - f1 (nd n (i + 1)) * ((1 / n) ^ 2 * (1 / 12))
        + f2 (nd n (i + 1)) * ((1 / n) ^ 3 * 0)
        - f3 (nd n (i + 1)) * ((1 / n) ^ 4 * (-1 / 720)) := by
    simp only [Φaux, hb', P1_one, P2_one, P3_one, P4_one]
  have hΦa : Φaux f f1 f2 f3 n i (nd n i)
      = f (nd n i) * (1 / n * (-1 / 2)) - f1 (nd n i) * ((1 / n) ^ 2 * (1 / 12))
        + f2 (nd n i) * ((1 / n) ^ 3 * 0)
        - f3 (nd n i) * ((1 / n) ^ 4 * (-1 / 720)) := by
    simp only [Φaux, ha', P1_zero, P2_zero, P3_zero, P4_zero]
  rw [hΦb, hΦa] at hFTC
  linear_combination hFTC

lemma sum_shift (F : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, F (i + 1) = ∑ i ∈ range n, F i + F n - F 0 := by
  have h1 := sum_range_succ F n
  have h2 := sum_range_succ' F n
  linarith

lemma sum_Icc_one_eq_sum_range (F : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, F i = ∑ i ∈ range n, F (i + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

/-- The Euler–Maclaurin remainder
`R = −n⁻⁴ Σ_{i<n} ∫_{i/n}^{(i+1)/n} f⁗(x) P₄(nx − i) dx = −n⁻⁴ ∫_0^1 f⁗(x) B̃₄(nx)/4! dx`. -/
def EMrem (f4 : ℝ → ℝ) (n : ℕ) : ℝ :=
  -(1 / n) ^ 4 * ∑ i ∈ range n, ∫ x in nd n i..nd n (i + 1), f4 x * P4 (n * x - i)

include hf hf1 hf2 hf3 hf4 in
/-- **Euler–Maclaurin formula** (two Bernoulli terms) on `[0,1]` with `n` subintervals:
`(1/n) Σ_{i=1}^n f(i/n) = ∫_0^1 f + (f(1) − f(0))/(2n) + (f'(1) − f'(0))/(12n²)
  − (f'''(1) − f'''(0))/(720n⁴) + R`. -/
theorem euler_maclaurin_eq (hn : 1 ≤ n) :
    1 / n * ∑ i ∈ Icc 1 n, f (i / n)
      = (∫ x in (0 : ℝ)..1, f x) + (f 1 - f 0) / (2 * n) + (f1 1 - f1 0) / (12 * n ^ 2)
        - (f3 1 - f3 0) / (720 * n ^ 4) + EMrem f4 n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  -- split the integral over the subintervals
  have hsplit : ∫ x in (0 : ℝ)..1, f x = ∑ i ∈ range n, ∫ x in nd n i..nd n (i + 1), f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => ?_), nd_zero, nd_self hn]
    have hsub : Set.uIcc (nd n k) (nd n (k + 1)) ⊆ Set.Icc 0 1 := by
      have hab : nd n k ≤ nd n (k + 1) := by
        unfold nd; push_cast
        apply div_le_div_of_nonneg_right _ hnpos.le; linarith
      rw [Set.uIcc_of_le hab]
      apply Set.Icc_subset_Icc (by unfold nd; positivity)
      unfold nd; rw [div_le_one hnpos]; exact_mod_cast hk
    exact (hfc.mono hsub).intervalIntegrable
  rw [hsplit, sum_congr rfl (fun i hi => em_interval hf hf1 hf2 hf3 hf4 hn (mem_range.mp hi))]
  -- the sum over the nodes
  have hS : ∑ i ∈ Icc 1 n, f (i / n) = ∑ i ∈ range n, f (nd n (i + 1)) :=
    sum_Icc_one_eq_sum_range (fun i => f (nd n i)) n
  rw [hS]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, EMrem]
  have e1 := sum_shift (fun i => f (nd n i)) n
  have e2 := sum_shift (fun i => f1 (nd n i)) n
  have e3 := sum_shift (fun i => f3 (nd n i)) n
  simp only [nd_zero, nd_self hn] at e1 e2 e3
  linear_combination (1 / (n : ℝ) / 2) * e1 + ((1 / (n : ℝ)) ^ 2 / 12) * e2
    - ((1 / (n : ℝ)) ^ 4 / 720) * e3

include hf4 in
/-- The remainder bound `|R| ≤ (1/720) n⁻⁴ ∫_0^1 |f⁗|`. -/
theorem euler_maclaurin_bound (hn : 1 ≤ n) :
    |EMrem f4 n| ≤ 1 / 720 / n ^ 4 * ∫ x in (0 : ℝ)..1, |f4 x| := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  -- geometry of the subintervals
  have hab : ∀ k, nd n k ≤ nd n (k + 1) := fun k => by
    unfold nd; push_cast
    apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have hsub : ∀ k < n, Set.uIcc (nd n k) (nd n (k + 1)) ⊆ Set.Icc 0 1 := fun k hk => by
    rw [Set.uIcc_of_le (hab k)]
    apply Set.Icc_subset_Icc (by unfold nd; positivity)
    unfold nd; rw [div_le_one hnpos]; exact_mod_cast hk
  have hint4 : ∀ k < n, IntervalIntegrable (fun x => |f4 x| / 720) volume (nd n k) (nd n (k + 1)) :=
    fun k hk => ((hf4.mono (hsub k hk)).intervalIntegrable.abs).div_const 720
  -- the bound on each subinterval
  have hJ : ∀ k < n, |∫ x in nd n k..nd n (k + 1), f4 x * P4 (n * x - k)|
      ≤ ∫ x in nd n k..nd n (k + 1), |f4 x| / 720 := fun k hk => by
    refine (intervalIntegral.abs_integral_le_integral_abs (hab k)).trans ?_
    have hintP : IntervalIntegrable (fun x => |f4 x * P4 (n * x - k)|) volume (nd n k)
        (nd n (k + 1)) :=
      ((hf4.mono (hsub k hk)).mul (continuous_P4_affine n k).continuousOn).intervalIntegrable.abs
    apply intervalIntegral.integral_mono_on (hab k) hintP (hint4 k hk)
    intro x hx
    have hs0 : 0 ≤ (n : ℝ) * x - k := by
      have := hx.1; unfold nd at this
      rw [div_le_iff₀ hnpos] at this; linarith
    have hs1 : (n : ℝ) * x - k ≤ 1 := by
      have := hx.2; unfold nd at this; push_cast at this
      rw [le_div_iff₀ hnpos] at this; linarith
    rw [abs_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_P4_le hs0 hs1) (abs_nonneg _)
  -- sum up
  have hsum : ∑ k ∈ range n, ∫ x in nd n k..nd n (k + 1), |f4 x| / 720
      = (∫ x in (0 : ℝ)..1, |f4 x|) / 720 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint4, nd_zero, nd_self hn,
      intervalIntegral.integral_div]
  unfold EMrem
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / n) ^ 4)]
  calc (1 / n) ^ 4 * |∑ k ∈ range n, ∫ x in nd n k..nd n (k + 1), f4 x * P4 (n * x - k)|
      ≤ (1 / n) ^ 4 * ∑ k ∈ range n, |∫ x in nd n k..nd n (k + 1), f4 x * P4 (n * x - k)| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ (1 / n) ^ 4 * ∑ k ∈ range n, ∫ x in nd n k..nd n (k + 1), |f4 x| / 720 := by
        gcongr with k hk; exact hJ k (mem_range.mp hk)
    _ = 1 / 720 / n ^ 4 * ∫ x in (0 : ℝ)..1, |f4 x| := by rw [hsum]; ring

end EM

/-! ## Stage 5: Theorem EDbound -/

/-- `D(τ) := −∫_0^1 g − 1 + (1 − e^{−τ})/τ`.  Classically `∫_0^1 g(u) du = −(γ + log τ + E₁(τ))`
(`E₁` the exponential integral, `γ` Euler's constant), so this is the paper's
`D(τ) = γ + log τ + E₁(τ) − 1 + (1 − e^{−τ})/τ`; that classical identity is not proved here. -/
def D (τ : ℝ) : ℝ := -(∫ u in (0 : ℝ)..1, g τ u) - 1 + (1 - exp (-τ)) / τ

/-- `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24`. -/
def δD (τ : ℝ) : ℝ := (τ ^ 2 - 10 * τ - 2 + 2 * exp (-τ)) / 24

/-- `K(τ) = (1/720)[|6 − τ⁴/4 − e^{−τ}(6 + 6τ + 3τ² + τ³)| + τ⁵/5 + (4/3)(1 − e^{−τ})τ³]`. -/
def K (τ : ℝ) : ℝ :=
  1 / 720 * (|6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + τ ^ 5 / 5
    + 4 / 3 * (1 - exp (-τ)) * τ ^ 3)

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

/-- **Theorem EDbound.**  For `τ > 0` and `d ≥ 1`,
`|EDEM(τ,d) − D(τ) − δD(τ)/d²| ≤ K(τ)/d⁴`.
(The paper assumes `d ≥ max(2, τ/π)`; the condition `d ≥ τ/π` is not needed because the
Bernoulli-tail bound `phi_tail` holds for all `x > 0`.) -/
theorem EDbound (τ : ℝ) (hτ : 0 < τ) (d : ℕ) (hd : 1 ≤ d) :
    |EDEM τ d - D τ - δD τ / d ^ 2| ≤ K τ / d ^ 4 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  -- Stage 1: the exact finite formula
  have h1 := EDEM_exact τ d hτ hd
  -- Stage 4 applied to `g` (Stage 2 supplies the smoothness)
  have hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (g τ) (iteratedDeriv 1 (g τ) x) x :=
    fun x _ => by
      have := hasDerivAt_iteratedDeriv_g τ 0 x
      rwa [iteratedDeriv_zero] at this
  have hEM := euler_maclaurin_eq (f := g τ) (f1 := iteratedDeriv 1 (g τ))
    (f2 := iteratedDeriv 2 (g τ)) (f3 := iteratedDeriv 3 (g τ)) (f4 := iteratedDeriv 4 (g τ)) hg0 (fun x _ => hasDerivAt_iteratedDeriv_g τ 1 x)
    (fun x _ => hasDerivAt_iteratedDeriv_g τ 2 x) (fun x _ => hasDerivAt_iteratedDeriv_g τ 3 x)
    (continuous_iteratedDeriv_g τ 4).continuousOn hd
  have hR := euler_maclaurin_bound (f4 := iteratedDeriv 4 (g τ))
    (continuous_iteratedDeriv_g τ 4).continuousOn hd
  have hR' : |EMrem (iteratedDeriv 4 (g τ)) d| ≤ 1 / 720 / d ^ 4 * (τ ^ 5 / 5) :=
    hR.trans (mul_le_mul_of_nonneg_left (integral_abs_g4_le τ hτ) (by positivity))
  -- Stage 3: the Bernoulli tail of `φ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, φ (τ / d) = 1 + τ / d / 2 + (τ / d) ^ 2 / 12 + ρ :=
    ⟨φ (τ / d) - 1 - τ / d / 2 - (τ / d) ^ 2 / 12, by ring⟩
  have hρb : |ρ| ≤ 4 / 3 * (τ / d) ^ 4 / 720 := by
    have := phi_tail (τ / d) (by positivity)
    rwa [hρ, show 1 + τ / d / 2 + (τ / d) ^ 2 / 12 + ρ - 1 - τ / d / 2 - (τ / d) ^ 2 / 12 = ρ
      by ring] at this
  -- boundary values of `g, g', g'''`
  have v0 : g τ 0 = -τ := g_zero τ
  have v1 : g τ 1 = exp (-τ) - 1 := g_one τ
  have v10 : iteratedDeriv 1 (g τ) 0 = τ ^ 2 / 2 := by rw [iteratedDeriv_g_zero]; push_cast; ring
  have v11 : iteratedDeriv 1 (g τ) 1 = 1 - exp (-τ) * (1 + τ) := by
    rw [iteratedDeriv_one_g τ one_ne_zero, g1]; simp
  have v30 : iteratedDeriv 3 (g τ) 0 = τ ^ 4 / 4 := by rw [iteratedDeriv_g_zero]; push_cast; ring
  have v31 : iteratedDeriv 3 (g τ) 1 = -6 * (exp (-τ) * (1 + τ + τ ^ 2 / 2 + τ ^ 3 / 6) - 1) := by
    rw [iteratedDeriv_three_g τ one_ne_zero, g3]; simp
  -- collecting the orders `d⁰, d⁻¹, d⁻²` (they give `D`, `0`, `δD`)
  have hdec : EDEM τ d - D τ - δD τ / d ^ 2
      = (6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)
        - EMrem (iteratedDeriv 4 (g τ)) d + (1 - exp (-τ)) / τ * ρ := by
    rw [h1, hEM, hρ, v0, v1, v10, v11, v30, v31]
    unfold D δD
    field_simp
    ring
  rw [hdec]
  have hE : exp (-τ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (1 - exp (-τ)) / τ := by apply div_nonneg <;> linarith
  have t1 : ∀ X Y Z : ℝ, |X - Y + Z| ≤ |X| + |Y| + |Z| := fun X Y Z => by
    have := abs_add_three X (-Y) Z
    rwa [abs_neg, ← sub_eq_add_neg] at this
  have t2 := mul_le_mul_of_nonneg_left hρb hc
  have hK : |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| / (720 * d ^ 4)
      + 1 / 720 / d ^ 4 * (τ ^ 5 / 5) + (1 - exp (-τ)) / τ * (4 / 3 * (τ / d) ^ 4 / 720)
      = K τ / d ^ 4 := by
    unfold K; field_simp
  calc |(6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)
        - EMrem (iteratedDeriv 4 (g τ)) d + (1 - exp (-τ)) / τ * ρ|
      ≤ |(6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)) / (720 * d ^ 4)|
        + |EMrem (iteratedDeriv 4 (g τ)) d| + |(1 - exp (-τ)) / τ * ρ| := t1 _ _ _
    _ = |6 - τ ^ 4 / 4 - exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| / (720 * d ^ 4)
        + |EMrem (iteratedDeriv 4 (g τ)) d| + (1 - exp (-τ)) / τ * |ρ| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 720 * d ^ 4), abs_mul,
          abs_of_nonneg hc]
    _ ≤ K τ / d ^ 4 := by rw [← hK]; linarith

end EulerMaclaurin

end

#print axioms EulerMaclaurin.EDEM_exact
#print axioms EulerMaclaurin.iteratedDeriv_four_g_bound
#print axioms EulerMaclaurin.phi_tail
#print axioms EulerMaclaurin.euler_maclaurin_eq
#print axioms EulerMaclaurin.euler_maclaurin_bound
#print axioms EulerMaclaurin.EDbound

