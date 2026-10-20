import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Geometric exponential sums

* `Rqc.one_sub_exp_mul_sum_exp_neg`: `(1 − e^{−a}) Σ_{j=1}^{N} e^{−a j} = e^{−a} − e^{−a (N+1)}`;
* `Rqc.sum_exp_neg_le`: `Σ_{j=1}^{N} e^{−a j} ≤ 1/a` for `a > 0`.
-/

open Real Finset BigOperators

namespace Rqc

/-- Closed form of the finite geometric sum with ratio `e^{−a}`:
`(1 − e^{−a}) Σ_{j=1}^{N} e^{−a j} = e^{−a} − e^{−a (N+1)}`. -/
theorem one_sub_exp_mul_sum_exp_neg (a : ℝ) (N : ℕ) :
    (1 - exp (-a)) * ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) = exp (-a) - exp (-(a * (N + 1))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have h : exp (-(a * ((n + 1 : ℕ) : ℝ))) = exp (-(a * (n + 1))) := by push_cast; ring_nf
    have h' : exp (-(a * (((n + 1 : ℕ) : ℝ) + 1))) = exp (-(a * (n + 1))) * exp (-a) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [h, h']
    ring

/-- `Σ_{j=1}^{N} e^{−a j} ≤ 1/a` for `a > 0` (geometric series, `e^a − 1 ≥ a`) -/
theorem sum_exp_neg_le (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) ≤ 1 / a := by
  have hr0 : 0 < exp (-a) := Real.exp_pos _
  have hr1 : exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1r : 0 < 1 - exp (-a) := sub_pos.2 hr1
  have hsum : (1 - exp (-a)) * ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) ≤ exp (-a) := by
    rw [one_sub_exp_mul_sum_exp_neg]
    linarith [Real.exp_pos (-(a * (N + 1)))]
  have hS : ∑ j ∈ Finset.Icc 1 N, exp (-(a * j)) ≤ exp (-a) / (1 - exp (-a)) := by
    rw [le_div_iff₀ h1r, mul_comm]; exact hsum
  -- `e^{−a}/(1 − e^{−a}) ≤ 1/a ⟺ a e^{−a} ≤ 1 − e^{−a} ⟺ (a + 1) e^{−a} ≤ e^{a} e^{−a} = 1`
  have hprod : exp a * exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have hae : (a + 1) * exp (-a) ≤ exp a * exp (-a) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hr0.le
  have hfrac : exp (-a) / (1 - exp (-a)) ≤ 1 / a := by
    rw [div_le_div_iff₀ h1r ha]
    nlinarith
  exact hS.trans hfrac

end Rqc
