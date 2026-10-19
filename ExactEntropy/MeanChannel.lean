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
# Lemma mean (mean channel, multiplicative form): the analytic core

For `d ≥ 2`, `τ > 0` and relative errors `|η_j| ≤ η̄ < 1`,
`|(1/d) Σ_{j=1}^{d−1} ((d−j)/j) (e^{−τ j (1+η_j)/d} − e^{−τ j/d})| ≤ η̄/(1−η̄)`.

The proof follows the paper: `|e^{−u} − 1| ≤ |u| e^{|u|}`, the termwise bound
`(τ j η̄/d) e^{−τ j (1−η̄)/d}`, `((d−j)/j)·(τ j η̄/d) ≤ τ η̄`, and the geometric-series bound
`Σ_{j=1}^{N} e^{−a j} ≤ e^{−a}/(1 − e^{−a}) = 1/(e^a − 1) ≤ 1/a`.
-/

open Real Finset BigOperators

namespace MeanChannel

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

/-- **Target (Lemma mean, analytic core).** -/
theorem mean_channel (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 < τ) (ηb : ℝ) (hηb0 : 0 ≤ ηb) (hηb : ηb < 1)
    (η : ℕ → ℝ) (hη : ∀ j ∈ Finset.Icc 1 (d - 1), |η j| ≤ ηb) :
    |(1 / (d : ℝ)) * ∑ j ∈ Finset.Icc 1 (d - 1),
        (((d : ℝ) - j) / j) * (exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d)))|
      ≤ ηb / (1 - ηb) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1ηb : 0 < 1 - ηb := sub_pos.2 hηb
  have ha : 0 < τ * (1 - ηb) / d := by positivity
  -- termwise bound: `|((d−j)/j)(e^{−τj(1+η_j)/d} − e^{−τj/d})| ≤ τ η̄ e^{−(τ(1−η̄)/d) j}`
  have hterm : ∀ j ∈ Finset.Icc 1 (d - 1),
      |(((d : ℝ) - j) / j) * (exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d)))|
        ≤ τ * ηb * exp (-(τ * (1 - ηb) / d * j)) := by
    intro j hj
    have hηj := hη j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjd : (j : ℝ) ≤ d - 1 := by
      have h : ((j + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (show j + 1 ≤ d by omega)
      push_cast at h
      linarith
    have hj0 : (0 : ℝ) < j := by linarith
    have hnn : 0 ≤ ((d : ℝ) - j) / j := div_nonneg (by linarith) hj0.le
    -- `u_j := τ j η_j / d`, `|u_j| ≤ τ j η̄ / d`
    have hu : |τ * j * η j / d| ≤ τ * j * ηb / d := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hτ hj0), abs_of_pos hd0]
      gcongr
    have hsplit : exp (-(τ * j * (1 + η j) / d))
        = exp (-(τ * j / d)) * exp (-(τ * j * η j / d)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcomb : exp (-(τ * j / d)) * exp (τ * j * ηb / d) = exp (-(τ * (1 - ηb) / d * j)) := by
      rw [← Real.exp_add]; congr 1; ring
    -- Step A: `|e^{−τj(1+η_j)/d} − e^{−τj/d}| ≤ (τ j η̄/d) e^{−τ j (1−η̄)/d}`
    have hA : |exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d))|
        ≤ (τ * j * ηb / d) * exp (-(τ * (1 - ηb) / d * j)) := by
      calc |exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d))|
          = exp (-(τ * j / d)) * |exp (-(τ * j * η j / d)) - 1| := by
            rw [hsplit, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ exp (-(τ * j / d)) * (|τ * j * η j / d| * exp |τ * j * η j / d|) :=
            mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_le _) (Real.exp_pos _).le
        _ ≤ exp (-(τ * j / d)) * ((τ * j * ηb / d) * exp (τ * j * ηb / d)) := by
            gcongr
        _ = (τ * j * ηb / d) * (exp (-(τ * j / d)) * exp (τ * j * ηb / d)) := by ring
        _ = (τ * j * ηb / d) * exp (-(τ * (1 - ηb) / d * j)) := by rw [hcomb]
    -- Step B: `((d−j)/j) · (τ j η̄/d) ≤ τ η̄`
    have hkey : ((d : ℝ) - j) / j * (τ * j * ηb / d) ≤ τ * ηb := by
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hj0 hd0)]
      nlinarith [mul_nonneg hj0.le (mul_nonneg (mul_nonneg hτ.le hj0.le) hηb0)]
    calc |(((d : ℝ) - j) / j) * (exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d)))|
        = (((d : ℝ) - j) / j) * |exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d))| := by
          rw [abs_mul, abs_of_nonneg hnn]
      _ ≤ (((d : ℝ) - j) / j) * ((τ * j * ηb / d) * exp (-(τ * (1 - ηb) / d * j))) :=
          mul_le_mul_of_nonneg_left hA hnn
      _ = ((((d : ℝ) - j) / j) * (τ * j * ηb / d)) * exp (-(τ * (1 - ηb) / d * j)) := by ring
      _ ≤ τ * ηb * exp (-(τ * (1 - ηb) / d * j)) :=
          mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
  have h1ηb' : 1 - ηb ≠ 0 := h1ηb.ne'
  rw [abs_mul, abs_of_pos (one_div_pos.2 hd0)]
  calc (1 / (d : ℝ)) * |∑ j ∈ Finset.Icc 1 (d - 1),
          (((d : ℝ) - j) / j) * (exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d)))|
      ≤ (1 / (d : ℝ)) * ∑ j ∈ Finset.Icc 1 (d - 1),
          |(((d : ℝ) - j) / j) * (exp (-(τ * j * (1 + η j) / d)) - exp (-(τ * j / d)))| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (d : ℝ)) * ∑ j ∈ Finset.Icc 1 (d - 1), τ * ηb * exp (-(τ * (1 - ηb) / d * j)) := by
        gcongr with j hj
        exact hterm j hj
    _ = (1 / (d : ℝ)) * (τ * ηb) * ∑ j ∈ Finset.Icc 1 (d - 1), exp (-(τ * (1 - ηb) / d * j)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 / (d : ℝ)) * (τ * ηb) * (1 / (τ * (1 - ηb) / d)) := by
        gcongr
        exact sum_exp_neg_le _ ha _
    _ = ηb / (1 - ηb) := by
        field_simp

end MeanChannel

#print axioms MeanChannel.abs_exp_neg_sub_one_le
#print axioms MeanChannel.sum_exp_neg_le
#print axioms MeanChannel.mean_channel
