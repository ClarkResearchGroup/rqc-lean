import EntropyRates.Coefficient.Defs
import EntropyRates.FirstOrderTerm.Defs
import ExactEntropy.EulerMaclaurin
import Mathlib.Analysis.Complex.ExponentialBounds
import ExactEntropy.Tools.EulerMaclaurinKernel

/-!
# The first-order profile `φ(τ)` and the `d⁻²` coefficient `g(τ)`

`φ(τ) = [τ(1 + e^{−τ}) − 2(1 − e^{−τ})]/τ² = τ ∫₀¹ x(1−x) e^{−τx} dx` is the `d → ∞` limit of the finite-`d`
profile `φ_d(τ) = −FirstOrderTerm.Phi τ d` (see `Profiles/PhiGap.lean`).
-/

open Real

namespace Profiles

/-- `φ(τ) = [τ(1 + e^{−τ}) − 2(1 − e^{−τ})]/τ²` -/
noncomputable def phiC (τ : ℝ) : ℝ := (τ * (1 + exp (-τ)) - 2 * (1 - exp (-τ))) / τ ^ 2

/-! ## Nonnegativity of the numerator `N(τ) = τ(1+e^{−τ}) − 2(1−e^{−τ})` -/

private lemma phiC_hasDerivAt_num (x : ℝ) :
    HasDerivAt (fun τ : ℝ => τ * (1 + exp (-τ)) - 2 * (1 - exp (-τ)))
      (1 - exp (-x) - x * exp (-x)) x := by
  have hexp : HasDerivAt (fun τ : ℝ => exp (-τ)) (-exp (-x)) x := EulerMaclaurin.hasDerivAt_expneg x
  have hA : HasDerivAt (fun τ : ℝ => τ * (1 + exp (-τ)))
      (1 * (1 + exp (-x)) + x * (-exp (-x))) x :=
    (hasDerivAt_id x).mul (hexp.const_add 1)
  have hB : HasDerivAt (fun τ : ℝ => 2 * (1 - exp (-τ))) (2 * exp (-x)) x := by
    have h1 : HasDerivAt (fun τ : ℝ => 1 - exp (-τ)) (exp (-x)) x :=
      (hexp.const_sub 1).congr_deriv (by ring)
    exact h1.const_mul 2
  exact (hA.sub hB).congr_deriv (by ring)

private lemma phiC_num_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ τ * (1 + exp (-τ)) - 2 * (1 - exp (-τ)) := by
  refine Rqc.nonneg_of_deriv_nonneg phiC_hasDerivAt_num (by norm_num) ?_ hτ
  intro x hx
  have h1 : x + 1 ≤ exp x := Real.add_one_le_exp x
  have h2 : (x + 1) * exp (-x) ≤ exp x * exp (-x) :=
    mul_le_mul_of_nonneg_right h1 (exp_pos (-x)).le
  have h3 : exp x * exp (-x) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [h2, h3]

theorem phiC_nonneg (τ : ℝ) (hτ : 0 < τ) : 0 ≤ phiC τ := by
  unfold phiC
  exact div_nonneg (phiC_num_nonneg hτ.le) (sq_nonneg τ)

/-! ## Upper bound `N(τ) ≤ τ²/5` -/

/-- `f(τ) = 1 - (1+τ) e^{-τ} - 2τ/5`; `f(0) = 0` and `f' ≤ 0`, so `f ≤ 0` on `[0,∞)`. -/
private lemma phiC_hasDerivAt_f (x : ℝ) :
    HasDerivAt (fun τ : ℝ => 1 - (1 + τ) * exp (-τ) - 2 * τ / 5)
      (x * exp (-x) - 2 / 5) x := by
  have hexp : HasDerivAt (fun τ : ℝ => exp (-τ)) (-exp (-x)) x := EulerMaclaurin.hasDerivAt_expneg x
  have hone : HasDerivAt (fun τ : ℝ => 1 + τ) 1 x := (hasDerivAt_id x).const_add 1
  have hprod : HasDerivAt (fun τ : ℝ => (1 + τ) * exp (-τ))
      (1 * exp (-x) + (1 + x) * (-exp (-x))) x :=
    hone.mul hexp
  have hlin : HasDerivAt (fun τ : ℝ => 2 * τ / 5) (2 / 5 : ℝ) x := by
    have : HasDerivAt (fun τ : ℝ => 2 * τ / 5) (2 * 1 / 5) x :=
      ((hasDerivAt_id x).const_mul 2).div_const 5
    simpa using this
  exact (((hasDerivAt_const x (1:ℝ)).sub hprod).sub hlin).congr_deriv (by ring)

private lemma phiC_f_nonpos {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - (1 + τ) * exp (-τ) - 2 * τ / 5 ≤ 0 := by
  have hnn : 0 ≤ -(1 - (1 + τ) * exp (-τ) - 2 * τ / 5) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun τ : ℝ => -(1 - (1 + τ) * exp (-τ) - 2 * τ / 5))
        (-(x * exp (-x) - 2 / 5)) x := fun x => (phiC_hasDerivAt_f x).neg
    refine Rqc.nonneg_of_deriv_nonneg hderiv (by norm_num) ?_ hτ
    intro x hx
    have hxe : x * exp (-x) ≤ exp (-1 : ℝ) := by
      have h1 : (x - 1) + 1 ≤ exp (x - 1) := Real.add_one_le_exp (x - 1)
      have h2 : x ≤ exp (x - 1) := by linarith
      have h3 : exp (x - 1) = exp x * exp (-1 : ℝ) := by
        rw [← Real.exp_add]; ring_nf
      have h4 : x * exp (-x) ≤ exp (x - 1) * exp (-x) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos (-x)).le
      have h5 : exp (x - 1) * exp (-x) = exp (-1 : ℝ) * (exp x * exp (-x)) := by
        rw [h3]; ring
      have h6 : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
      rw [h5, h6] at h4
      linarith
    have he1 : exp (-1 : ℝ) ≤ 2 / 5 := by
      have h9 : (2.7182818283 : ℝ) < exp 1 := Real.exp_one_gt_d9
      have h10 : exp (-1 : ℝ) * exp 1 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [exp_pos (-1 : ℝ), exp_pos (1 : ℝ)]
    linarith
  linarith

private lemma phiC_f_nonpos' {τ : ℝ} (hτ : 0 ≤ τ) :
    1 - exp (-τ) - τ * exp (-τ) - 2 * τ / 5 ≤ 0 := by
  have h := phiC_f_nonpos hτ
  have heq : (1 + τ) * exp (-τ) = exp (-τ) + τ * exp (-τ) := by ring
  linarith [h, heq]

private lemma phiC_hasDerivAt_g (x : ℝ) :
    HasDerivAt (fun τ : ℝ => τ ^ 2 / 5 - (τ * (1 + exp (-τ)) - 2 * (1 - exp (-τ))))
      (2 * x / 5 - (1 - exp (-x) - x * exp (-x))) x := by
  have hsq1 : HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hsq : HasDerivAt (fun τ : ℝ => τ ^ 2 / 5) (2 * x / 5) x := hsq1.div_const 5
  exact hsq.sub (phiC_hasDerivAt_num x)

private lemma phiC_g_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ τ ^ 2 / 5 - (τ * (1 + exp (-τ)) - 2 * (1 - exp (-τ))) := by
  refine Rqc.nonneg_of_deriv_nonneg phiC_hasDerivAt_g (by norm_num) ?_ hτ
  intro x hx
  linarith [phiC_f_nonpos' hx]

theorem phiC_le (τ : ℝ) (hτ : 0 < τ) : phiC τ ≤ 1 / 5 := by
  unfold phiC
  have hτ2 : (0:ℝ) < τ ^ 2 := by positivity
  rw [div_le_iff₀ hτ2]
  have hg := phiC_g_nonneg hτ.le
  nlinarith [hg]

/-! ## `Coefficient.g`: nonnegativity and the `(1+τ)²` upper bound -/

theorem g_nonneg (τ : ℝ) (hτ : 0 ≤ τ) : 0 ≤ Coefficient.g τ := by
  unfold Coefficient.g
  have h : 1 - τ ≤ exp (-τ) := by
    have := Real.add_one_le_exp (-τ)
    linarith
  nlinarith [h, sq_nonneg τ]

theorem g_le (τ : ℝ) (hτ : 0 ≤ τ) : Coefficient.g τ ≤ 11 / 24 * (1 + τ) ^ 2 := by
  unfold Coefficient.g
  have h : exp (-τ) ≤ 1 := by
    have : exp (-τ) ≤ exp 0 := exp_le_exp.mpr (by linarith)
    simpa using this
  nlinarith [h]

end Profiles
