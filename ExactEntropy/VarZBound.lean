import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import RqcLean.Analysis.ExpLog

/-!
# The variance bound `Var Z ≤ τ²/(2d²) e^{τ/d}` (Corollary VarZ, second half)

Given the closed form
`Var Z = (d+1)/(2d)·(1 + p₂/(d(d+1)))^t + (d−1)/(2d)·(1 − p₂/(d(d−1)))^t − 1`
(formalised elsewhere), this file proves the inequality
`Var Z ≤ τ²/(2d²) (1 − 1/d²) e^{τ(d−1)/d²}` (`varZ_bound`) that follows it in the paper,
with `τ := t·d·p₂/(d²−1)`.

The proof follows the paper: `(1+x)^t ≤ e^{tx}` for `x ≥ −1`, then the quadratic bounds
`e^x ≤ 1 + x + (x²/2) e^x` for `x ≥ 0` and `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`, and finally an
exact algebraic cancellation.
-/

open Real Set
open Rqc

namespace VarZBound

/-- **Corollary VarZ (second half), first bound.**  With `τ := t d p₂/(d²−1)`,
`Var Z ≤ τ²/(2d²) (1 − 1/d²) e^{τ(d−1)/d²}`, where `Var Z` is the closed form
`(d+1)/(2d)(1 + p₂/(d(d+1)))^t + (d−1)/(2d)(1 − p₂/(d(d−1)))^t − 1`. -/
theorem varZ_bound (d : ℝ) (hd : 2 ≤ d) (p2 : ℝ) (hp0 : 0 ≤ p2) (hp : p2 ≤ d * (d - 1)) (t : ℕ) :
    let τ := (t : ℝ) * d * p2 / (d ^ 2 - 1)
    (d + 1) / (2 * d) * (1 + p2 / (d * (d + 1))) ^ t
        + (d - 1) / (2 * d) * (1 - p2 / (d * (d - 1))) ^ t - 1
      ≤ τ ^ 2 / (2 * d ^ 2) * (1 - 1 / d ^ 2) * exp (τ * (d - 1) / d ^ 2) := by
  intro τ
  have hτ : τ = (t : ℝ) * d * p2 / (d ^ 2 - 1) := rfl
  clear_value τ
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hd1' : 0 < d + 1 := by linarith
  have hd2 : 0 < d ^ 2 - 1 := by nlinarith
  have hdne : d ≠ 0 := hd0.ne'
  have hd2ne : d ^ 2 - 1 ≠ 0 := hd2.ne'
  have hτ0 : 0 ≤ τ := by
    rw [hτ]; exact div_nonneg (by positivity) hd2.le
  -- the two exponents
  have ha0 : 0 ≤ p2 / (d * (d + 1)) := by positivity
  have hb0 : 0 ≤ p2 / (d * (d - 1)) := div_nonneg hp0 (by positivity)
  have hb1 : p2 / (d * (d - 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hp
  have hα : (t : ℝ) * (p2 / (d * (d + 1))) = τ * (d - 1) / d ^ 2 := by
    rw [hτ]; field_simp; ring
  have hβ : (t : ℝ) * (p2 / (d * (d - 1))) = τ * (d + 1) / d ^ 2 := by
    rw [hτ]; field_simp; ring
  -- `(1+x)^t ≤ e^{tx}`
  have h1 : (1 + p2 / (d * (d + 1))) ^ t ≤ exp (t * (p2 / (d * (d + 1)))) :=
    one_add_pow_le_exp_nat_mul (by linarith) t
  have h2 : (1 - p2 / (d * (d - 1))) ^ t ≤ exp (-(t * (p2 / (d * (d - 1))))) := by
    have := one_add_pow_le_exp_nat_mul (x := -(p2 / (d * (d - 1)))) (by linarith) t
    rwa [← sub_eq_add_neg, mul_neg] at this
  -- quadratic bounds
  have h3 := exp_le_one_add_add_sq_half_mul_exp (x := t * (p2 / (d * (d + 1)))) (by positivity)
  have h4 := exp_neg_le_one_sub_add_sq_half (x := t * (p2 / (d * (d - 1)))) (by positivity)
  rw [hα] at h1 h3
  rw [hβ] at h2 h4
  have h13 := h1.trans h3
  have h24 := h2.trans h4
  have hc1 : 0 ≤ (d + 1) / (2 * d) := by positivity
  have hc2 : 0 ≤ (d - 1) / (2 * d) := div_nonneg hd1.le (by positivity)
  have hE : 1 ≤ exp (τ * (d - 1) / d ^ 2) := by
    exact Real.one_le_exp (div_nonneg (mul_nonneg hτ0 hd1.le) (by positivity))
  -- exact algebraic cancellation
  have key : (d + 1) / (2 * d) *
        (1 + τ * (d - 1) / d ^ 2 + (τ * (d - 1) / d ^ 2) ^ 2 / 2 * exp (τ * (d - 1) / d ^ 2))
      + (d - 1) / (2 * d) *
        (1 - τ * (d + 1) / d ^ 2 + (τ * (d + 1) / d ^ 2) ^ 2 / 2 * exp (τ * (d - 1) / d ^ 2)) - 1
      = τ ^ 2 / (2 * d ^ 2) * (1 - 1 / d ^ 2) * exp (τ * (d - 1) / d ^ 2) := by
    field_simp
    ring
  have hBE : (d - 1) / (2 * d) * (1 - τ * (d + 1) / d ^ 2 + (τ * (d + 1) / d ^ 2) ^ 2 / 2)
      ≤ (d - 1) / (2 * d) *
        (1 - τ * (d + 1) / d ^ 2 + (τ * (d + 1) / d ^ 2) ^ 2 / 2 * exp (τ * (d - 1) / d ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hc2
    have : 0 ≤ (τ * (d + 1) / d ^ 2) ^ 2 / 2 := by positivity
    nlinarith
  have hA := mul_le_mul_of_nonneg_left h13 hc1
  have hB := mul_le_mul_of_nonneg_left h24 hc2
  linarith

end VarZBound

#print axioms VarZBound.varZ_bound
