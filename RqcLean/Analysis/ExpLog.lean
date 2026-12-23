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
import RqcLean.Analysis.Monotone

/-!
# Elementary exponential inequalities

* `Rqc.exp_neg_le_one_sub_add_sq_half`: `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`;
* `Rqc.exp_neg_le_one_sub_half`: `e^{−x} ≤ 1 − x/2` for `0 ≤ x ≤ 1`;
* `Rqc.exp_le_one_add_add_sq_half_mul_exp`: `e^x ≤ 1 + x + (x²/2) e^x` for `x ≥ 0`;
* `Rqc.one_add_pow_le_exp_nat_mul`: `(1 + x)^t ≤ e^{t x}` for `x ≥ −1`;
* `Rqc.abs_exp_neg_sub_one_le`: `|e^{−u} − 1| ≤ |u| e^{|u|}`;
* `Rqc.exp_avg_le_of_avg_le`: if a bounded two-valued step has average at most `−δ`, then `exp (a · step)` has average
  at most `e^{−a δ / 2}` for small `a ≥ 0`.
-/

section ExpInequalities

open Real Set

namespace Rqc

/-- For `x ≥ 0`, `e^{-x} ≤ 1 - x + x²/2`.  (Quadratic bound `e^y ≤ 1 + y + y²/2` at `y = -x ≤ 0`,
where `e^{max(y,0)} = 1`.)  Proved without calculus from `1 + x + x²/2 ≤ e^x`. -/
theorem exp_neg_le_one_sub_add_sq_half {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
  calc (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
        nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ (1 - x + x ^ 2 / 2) * exp x := by gcongr

/-- For `x ≥ 0`, `e^x ≤ 1 + x + (x²/2) e^x`.  (Quadratic bound `e^x ≤ 1 + x + (x²/2) e^{max(x,0)}`
for `x ≥ 0`.)  Proved by monotonicity of `g(x) = 1 + x + (x²/2)e^x − e^x` on `[0, ∞)`, whose
derivative `1 + x e^x + (x²/2) e^x − e^x` is nonnegative because `e^x (1 − x) ≤ 1`. -/
theorem exp_le_one_add_add_sq_half_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    exp x ≤ 1 + x + x ^ 2 / 2 * exp x := by
  let g : ℝ → ℝ := fun y => 1 + y + y ^ 2 / 2 * exp y - exp y
  have hg : ∀ y, HasDerivAt g (1 + y * exp y + y ^ 2 / 2 * exp y - exp y) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 * exp y) (y * exp y + y ^ 2 / 2 * exp y) y := by
      have := ((hasDerivAt_pow 2 y).div_const 2).mul (Real.hasDerivAt_exp y)
      convert this using 1
      push_cast
      ring
    have := (((hasDerivAt_id y).const_add 1).add h1).sub (Real.hasDerivAt_exp y)
    exact this.congr_deriv (by ring)
  have hg0 : 0 ≤ g x := by
    refine nonneg_Ici_of_hasDerivAt_nonneg (a := 0) (fun y _ => hg y) (fun y hy => ?_) (by simp [g]) hx
    have h1 : exp y * (1 - y) ≤ 1 := by
      have h := Real.add_one_le_exp (-y)
      rw [Real.exp_neg] at h
      calc exp y * (1 - y) ≤ exp y * (exp y)⁻¹ := by
            gcongr
            linarith
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos y).ne'
    have h2 : 0 ≤ y ^ 2 / 2 * exp y := by positivity
    nlinarith
  simp only [g] at hg0
  linarith

/-- `(1 + x)^t ≤ e^{t x}` for `x ≥ -1`. -/
theorem one_add_pow_le_exp_nat_mul {x : ℝ} (hx : -1 ≤ x) (t : ℕ) :
    (1 + x) ^ t ≤ exp (t * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) t

end Rqc

end ExpInequalities

section ExpPowerBounds

open Real Finset BigOperators

namespace Rqc

/-- `|e^{−u} − 1| ≤ |u| e^{|u|}` -/
theorem abs_exp_neg_sub_one_le (u : ℝ) : |exp (-u) - 1| ≤ |u| * exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · -- `u ≥ 0`: `0 ≤ 1 − e^{−u} ≤ u ≤ u e^{u}`
    rw [abs_of_nonneg hu]
    have h1 : -u + 1 ≤ exp (-u) := Real.add_one_le_exp (-u)
    have h2 : exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 : 1 ≤ exp u := Real.one_le_exp hu
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hu (sub_nonneg.2 h3)]
    · nlinarith [mul_nonneg hu (Real.exp_pos u).le]
  · -- `u < 0`: `e^{−u} − 1 ≥ 0`, and `(u+1) e^{−u} ≤ e^{u} e^{−u} = 1`
    rw [abs_of_neg hu]
    have h1 : u + 1 ≤ exp u := Real.add_one_le_exp u
    have h2 : 1 ≤ exp (-u) := Real.one_le_exp (by linarith)
    have hprod : exp u * exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h4 : (u + 1) * exp (-u) ≤ exp u * exp (-u) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- For `0 ≤ x ≤ 1` the exponential `e^{−x}` is at most `1 − x/2`. -/
theorem exp_neg_le_one_sub_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp (-x) ≤ 1 - x / 2 := by
  linarith [exp_neg_le_one_sub_add_sq_half h0, mul_le_mul_of_nonneg_left h1 h0, sq x]

/-- An average decrease of a bounded two-valued step gives an average decrease of its exponential: if `|x|, |y| ≤ D`,
`c x + (1 − c) y ≤ −δ` and `2 a D² ≤ δ`, then `c e^{a x} + (1 − c) e^{a y} ≤ e^{−a δ / 2}`. -/
theorem exp_avg_le_of_avg_le {c x y D δ a : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : |x| ≤ D) (hy : |y| ≤ D) (hD : 1 ≤ D)
    (hδ : δ ≤ 1) (h : c * x + (1 - c) * y ≤ -δ) (ha : 0 ≤ a) (ha' : a * (2 * D ^ 2) ≤ δ) :
    c * exp (a * x) + (1 - c) * exp (a * y) ≤ exp (-(a * δ / 2)) := by
  have haD : a * D ≤ 1 := by
    have h1 : D ≤ D ^ 2 := le_self_pow₀ hD two_ne_zero
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 := mul_nonneg ha (sq_nonneg D)
    linarith
  have key : ∀ z : ℝ, |z| ≤ D → exp (a * z) ≤ 1 + a * z + a * (δ / 2) := by
    intro z hz
    have h1 : |a * z| ≤ a * D := by
      rw [abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left hz ha
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h1.trans haD))).2
    have h3 : (a * z) ^ 2 ≤ (a * D) ^ 2 := by
      rw [← sq_abs (a * z)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h4 : (a * D) ^ 2 ≤ a * (δ / 2) := by
      have := mul_le_mul_of_nonneg_left ha' ha
      nlinarith only [this]
    linarith
  have e1 := mul_le_mul_of_nonneg_left (key x hx) hc
  have e2 := mul_le_mul_of_nonneg_left (key y hy) (sub_nonneg.2 hc')
  have e3 := mul_le_mul_of_nonneg_left h ha
  have e4 := Real.add_one_le_exp (-(a * δ / 2))
  nlinarith only [e1, e2, e3, e4]

end Rqc

end ExpPowerBounds
