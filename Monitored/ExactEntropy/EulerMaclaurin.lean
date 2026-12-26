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
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# `EDEM(τ,d)` and its difference from the limit profile

For `τ > 0`, `d ≥ 1`, with `H_d = Σ_{i=1}^d 1/i`,

  `EDEM(τ,d) = H_d − 1 + τ(d−1)/(2d²) − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) e^{−τ j/d}`

is compared with `D(τ) + δD(τ)/d²`, where

  `D(τ)  = −∫_0^1 g − 1 + (1 − e^{−τ})/τ`   (`g(u) = (e^{−τu} − 1)/u`; classically
           `∫_0^1 g = −(γ + log τ + E₁(τ))`, which is *not* proved here),
  `δD(τ) = (τ² − 10τ − 2 + 2e^{−τ})/24`.

* `EDEM_exact`: the exact finite formula for `EDEM`.
* `EDEM_sub_eq`: `EDEM − D − δD/d² = EDgap + phiRem` for `τ > 0`, with
  `phiRem(τ) = ((1 − e^{−τ})/τ)(φ(x) − 1 − x/2 − x²/12)`, `x = τ/d`, `φ(x) = x/(1 − e^{−x})`, and `EDgap` differentiable in
  every real `τ`, `EDgap(0) = 0`.
* `hasDerivAt_EDgap`, `EDgap'_eq`: the derivative of `EDgap` in `τ` is `phiRem`. So
  `EDEM − D − δD/d² = phiRem(τ) + ∫_0^τ phiRem`, and the bound of `phiRem` (`abs_phiRem_le`, from `phi_tail`) bounds both terms.
  The resulting theorems `EDbound_tilde` and `EDbound` are in `ExactEntropy/EulerMaclaurinJ.lean`.
* `hasDerivAt_g_tau`, `hasDerivAt_integral_g`, `integral_exp_neg_mul`: `g` and `∫_0^1 g` as functions of `τ`; also used by
  `ExactEntropy/Analysis/DBounds.lean`.
* `K(τ)`: the constant of `EDbound`.
-/

open Real Finset MeasureTheory

noncomputable section

namespace EulerMaclaurin

/-- `EDEM(τ,d) = H_d − 1 + τ(d−1)/(2d²) − (1/d) Σ_{j=1}^{d−1} ((d−j)/j) e^{−τ j/d}`. -/
def EDEM (τ : ℝ) (d : ℕ) : ℝ :=
  H d - 1 + τ * (d - 1) / (2 * d ^ 2)
    - (1 / d) * ∑ j ∈ Icc 1 (d - 1), ((d : ℝ) - j) / j * exp (-τ * j / d)

/-- The exact formula for `EDEM` after cancelling `H_d` (the display before (5) in the proof of
Theorem EDbound):
`EDEM = −1 + τ(d−1)/(2d²) − (1/d) Σ_{i=1}^d g(i/d) + e^{−τ}/d + (−1/d + (1 − e^{−τ}) φ(τ/d)/τ)`. -/
theorem EDEM_exact (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) :
    EDEM τ d = -1 + τ * (d - 1) / (2 * d ^ 2) - (1 / d) * ∑ i ∈ Icc 1 d, g τ (i / d)
      + exp (-τ) / d + (-1 / d + (1 - exp (-τ)) * φ (τ / d) / τ) := by
  have hexp : ∀ j : ℕ, exp (-τ * j / d) = exp (-τ / d) ^ j := fun j => by
    rw [← exp_nat_mul]; congr 1; ring
  have hrd : exp (-τ / d) ^ d = exp (-τ) := by
    rw [← exp_nat_mul]; congr 1; field_simp
  unfold EDEM
  rw [sum_congr rfl (fun j _ => by rw [hexp j]), sum_weights, Φ_pred _ _ hd, Φ_eq τ d hd, hrd,
    ← Γ_eq τ d hτ hd]
  field_simp
  ring

/-! ## The limit profile -/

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

/-! ## Derivatives in `τ` -/

/-- `∂/∂τ g(τ,u) = −e^{−τu}`, for every fixed `u` (including `u = 0`). -/
lemma hasDerivAt_g_tau (u x : ℝ) : HasDerivAt (fun τ : ℝ => g τ u) (-exp (-x * u)) x := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h : HasDerivAt (fun τ : ℝ => -τ) (-1 : ℝ) x := (hasDerivAt_id x).neg
    simpa [g_zero] using h
  · have h1 : HasDerivAt (fun τ : ℝ => -τ * u) (-u) x := by
      have := (hasDerivAt_id x).neg.mul_const u
      simpa using this
    have h2 : HasDerivAt (fun τ : ℝ => exp (-τ * u)) (exp (-x * u) * (-u)) x := h1.exp
    have h3 : HasDerivAt (fun τ : ℝ => exp (-τ * u) - 1) (exp (-x * u) * (-u)) x :=
      h2.sub_const 1
    have h4 : HasDerivAt (fun τ : ℝ => (exp (-τ * u) - 1) / u)
        (exp (-x * u) * (-u) / u) x := h3.div_const u
    have h5 : HasDerivAt (fun τ : ℝ => (exp (-τ * u) - 1) / u) (-exp (-x * u)) x :=
      h4.congr_deriv (by field_simp)
    simpa [g_of_ne hu] using h5

/-- `∫₀¹ e^{−τu} du = (1 − e^{−τ})/τ` -/
lemma integral_exp_neg_mul {τ : ℝ} (hτ : τ ≠ 0) :
    (∫ u in (0 : ℝ)..1, exp (-τ * u)) = (1 - exp (-τ)) / τ := by
  have hderiv : ∀ u ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => -exp (-τ * u) / τ) (exp (-τ * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => -τ * u) (-τ) u := by
      have := (hasDerivAt_id u).const_mul (-τ)
      simpa using this
    have h2 : HasDerivAt (fun u : ℝ => exp (-τ * u)) (exp (-τ * u) * (-τ)) u := h1.exp
    have h3 := h2.neg
    have h4 := h3.div_const τ
    refine h4.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun u => exp (-τ * u)) MeasureTheory.volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  ring

/-- `∂/∂τ ∫₀¹ g(τ,u) du = ∫₀¹ −e^{−τu} du` for every real `τ`, by differentiation under the integral. -/
lemma hasDerivAt_integral_g (τ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..1, g x u) (∫ u in (0 : ℝ)..1, -exp (-τ * u)) τ := by
  have hs : Set.Ioi (τ - 1) ∈ nhds τ := isOpen_Ioi.mem_nhds (by simp)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => g x u) (F' := fun x u => -exp (-x * u)) (x₀ := τ)
    (bound := fun _ : ℝ => exp (|τ| + 1)) hs
    (Filter.Eventually.of_forall fun x =>
      (contDiff_g x (n := (0 : WithTop ℕ∞))).continuous.aestronglyMeasurable)
    ((contDiff_g τ (n := (0 : WithTop ℕ∞))).continuous.intervalIntegrable 0 1)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u hu x hx => by
      have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (zero_le_one)] at hu
      have hx' : τ - 1 < x := hx
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
      have h1 : -x ≤ |τ| + 1 := by linarith [neg_abs_le τ]
      have h2 : -x * u ≤ (|τ| + 1) * u := mul_le_mul_of_nonneg_right h1 hu'.1.le
      have h3 : (|τ| + 1) * u ≤ |τ| + 1 := mul_le_of_le_one_right (by positivity) hu'.2
      exact Real.exp_le_exp.mpr (h2.trans h3))
    (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => exp (|τ| + 1)) MeasureTheory.volume 0 1)
    (Filter.Eventually.of_forall fun u _ x _ => hasDerivAt_g_tau u x)).2

/-! ## The difference `EDEM − D − δD/d²` -/

/-- `phiRem(τ) = ((1 − e^{−τ})/τ)(φ(x) − 1 − x/2 − x²/12)` at `x = τ/d` -/
def phiRem (τ : ℝ) (d : ℕ) : ℝ :=
  (1 - exp (-τ)) / τ * (φ (τ / d) - 1 - τ / d / 2 - (τ / d) ^ 2 / 12)

/-- `EDgap(τ) = ∫₀¹ g − (1/d) Σ_{i=1}^d g(i/d) + (τ − (1 − e^{−τ}))/(2d)
+ (−τ/12 − τ²/24 + (1 − e^{−τ})(1 + τ)/12)/d²`, differentiable at every real `τ` -/
def EDgap (τ : ℝ) (d : ℕ) : ℝ :=
  (∫ u in (0 : ℝ)..1, g τ u) - (1 / d) * ∑ i ∈ Icc 1 d, g τ (i / d)
    + (τ - (1 - exp (-τ))) / (2 * d)
    + (-τ / 12 - τ ^ 2 / 24 + (1 - exp (-τ)) * (1 + τ) / 12) / d ^ 2

/-- the derivative of `EDgap` in `τ`, before the geometric sum is evaluated -/
def EDgap' (τ : ℝ) (d : ℕ) : ℝ :=
  (∫ u in (0 : ℝ)..1, -exp (-τ * u)) + (1 / d) * ∑ i ∈ Icc 1 d, exp (-τ * (i / d))
    + (1 - exp (-τ)) / (2 * d) - τ * (1 - exp (-τ)) / 12 / d ^ 2

/-- `EDEM − D − δD/d² = EDgap + phiRem`: the function `φ` of `EDEM_exact` occurs only in `phiRem`. -/
lemma EDEM_sub_eq (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) :
    EDEM τ d - D τ - δD τ / d ^ 2 = EDgap τ d + phiRem τ d := by
  have h1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have h2 : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega))
  rw [EDEM_exact τ d hτ hd]
  unfold D δD EDgap phiRem
  linear_combination ((1 - exp (-τ)) / (2 * d) + (1 - exp (-τ)) * τ / (12 * d ^ 2)) * h1
    + τ / (2 * d) * h2

lemma hasDerivAt_EDgap (d : ℕ) (τ : ℝ) : HasDerivAt (fun x => EDgap x d) (EDgap' τ d) τ := by
  have hE := hasDerivAt_expneg τ
  have h1 := hasDerivAt_integral_g τ
  have h2 : HasDerivAt (fun x : ℝ => ∑ i ∈ Icc 1 d, g x (i / d))
      (∑ i ∈ Icc 1 d, -exp (-τ * (i / d))) τ :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_g_tau (i / d) τ
  have h3 : HasDerivAt (fun x : ℝ => (x - (1 - exp (-x))) / (2 * (d : ℝ)))
      ((1 - exp (-τ)) / (2 * d)) τ :=
    (((hasDerivAt_id' τ).sub (hE.const_sub 1)).div_const (2 * (d : ℝ))).congr_deriv (by ring)
  have ha : HasDerivAt (fun x : ℝ => -x / 12) (-1 / 12) τ := (hasDerivAt_id' τ).neg.div_const 12
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * τ) τ :=
    (hasDerivAt_pow 2 τ).congr_deriv (by norm_num)
  have hc : HasDerivAt (fun x : ℝ => (1 - exp (-x)) * (1 + x))
      (exp (-τ) * (1 + τ) + (1 - exp (-τ))) τ :=
    ((hE.const_sub 1).mul ((hasDerivAt_id' τ).const_add 1)).congr_deriv (by ring)
  have h4 : HasDerivAt
      (fun x : ℝ => (-x / 12 - x ^ 2 / 24 + (1 - exp (-x)) * (1 + x) / 12) / (d : ℝ) ^ 2)
      (-(τ * (1 - exp (-τ)) / 12 / d ^ 2)) τ :=
    (((ha.sub (hsq.div_const 24)).add (hc.div_const 12)).div_const ((d : ℝ) ^ 2)).congr_deriv
      (by ring)
  unfold EDgap EDgap'
  refine (((h1.sub (h2.const_mul (1 / (d : ℝ)))).add h3).add h4).congr_deriv ?_
  rw [Finset.sum_neg_distrib]
  ring

/-- `EDgap' = phiRem` for `τ > 0`, by the geometric sum `Γ_eq` -/
lemma EDgap'_eq (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) : EDgap' τ d = phiRem τ d := by
  have h1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have hS : ∑ i ∈ Icc 1 d, exp (-τ * (i / d)) = Γ (exp (-τ / d)) (d - 1) + exp (-τ) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [sum_Icc_succ_top (by omega), Nat.add_sub_cancel, div_self hk, mul_one]
    unfold Γ
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    congr 1
    ring
  have hS' : (1 / (d : ℝ)) * ∑ i ∈ Icc 1 d, exp (-τ * (i / d))
      = (1 - exp (-τ)) * φ (τ / d) / τ - (1 - exp (-τ)) / d := by
    rw [hS]
    linear_combination Γ_eq τ d hτ hd
  unfold EDgap' phiRem
  rw [hS', intervalIntegral.integral_neg, integral_exp_neg_mul hτ.ne']
  linear_combination ((1 - exp (-τ)) / (2 * d) + (1 - exp (-τ)) * τ / (12 * d ^ 2)) * h1

/-- `EDgap(0) = 0` -/
lemma EDgap_zero (d : ℕ) : EDgap 0 d = 0 := by
  have hg : ∀ u : ℝ, g 0 u = 0 := fun u => by simp [g]
  simp [EDgap, hg]

/-- `|phiRem(τ)| ≤ (4/3) τ³(1 − e^{−τ})/(720 d⁴)`, from `phi_tail` -/
lemma abs_phiRem_le (τ : ℝ) (d : ℕ) (hτ : 0 < τ) (hd : 1 ≤ d) :
    |phiRem τ d| ≤ 4 / 3 * (τ ^ 3 * (1 - exp (-τ))) / (720 * d ^ 4) := by
  have h1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have hE : exp (-τ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (1 - exp (-τ)) / τ := div_nonneg (by linarith) hτ.le
  unfold phiRem
  rw [abs_mul, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (phi_tail (τ / d) (div_pos hτ (Nat.cast_pos.2 hd))) hc).trans_eq ?_
  linear_combination (4 / 3 * τ ^ 3 * (1 - exp (-τ)) / (720 * d ^ 4)) * h1

end EulerMaclaurin

end
