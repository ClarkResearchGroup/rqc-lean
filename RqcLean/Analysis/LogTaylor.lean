import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Taylor-type bounds for the logarithm

Pointwise bounds for `log(1+x)` on a neighbourhood of `0`.

* `Rqc.abs_log_one_add_sub_le_sq`: `|log(1+u) − u| ≤ u²` for `u ≥ −1/2` (with the halves
  `abs_log_one_add_sub_le_sq_of_nonneg`, `abs_log_one_add_sub_le_sq_of_nonpos`);
* `Rqc.abs_log_one_add_le`: `|log(1+x)| ≤ |x|/(1−e)` for `|x| ≤ e < 1`;
* `Rqc.log_one_add_ge_cubic`: `log(1+x) ≥ x − x²/2 − |x|³/(3(1−|x|))` for `|x| < 1`, proved by
  monotonicity of the auxiliary function `Rqc.LogTaylor.cubicRemainder`.
-/

section AbsLogBounds

open Real

namespace Rqc

/-- `|log(1+u) − u| ≤ u²` for `u ≥ 0`. -/
theorem abs_log_one_add_sub_le_sq_of_nonneg (u : ℝ) (hu : 0 ≤ u) : |log (1 + u) - u| ≤ u ^ 2 := by
  have h1 : log (1 + u) ≤ u := by
    have := log_le_sub_one_of_pos (x := 1 + u) (by linarith)
    linarith
  have h2 : u - u ^ 2 ≤ log (1 + u) := by
    have h := one_sub_inv_le_log_of_pos (x := 1 + u) (by linarith)
    -- 1 - 1/(1+u) = u/(1+u) ≥ u - u²
    have hpos : 0 < 1 + u := by linarith
    have : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [inv_eq_one_div, show (1:ℝ) - 1 / (1 + u) = u / (1 + u) by field_simp; ring, le_div_iff₀ hpos]
      nlinarith
    linarith
  rw [abs_le]; constructor <;> nlinarith

/-- `|log(1+u) − u| ≤ u²` for `−1/2 ≤ u ≤ 0`, from the five-term Taylor estimate. -/
theorem abs_log_one_add_sub_le_sq_of_nonpos (u : ℝ) (hu : -1/2 ≤ u) (hu0 : u ≤ 0) : |log (1 + u) - u| ≤ u ^ 2 := by
  -- Mathlib: |Σ_{i<n} x^{i+1}/(i+1) + log(1-x)| ≤ |x|^{n+1}/(1-|x|) for |x| < 1; take x = -u, n = 4
  have hx : |(-u)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := abs_log_sub_add_sum_range_le hx 4
  have hx' : |(-u)| = -u := abs_of_nonneg (by linarith)
  rw [hx'] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  -- h : |(-u + u^2/2 - u^3/3 + u^4/4 - u^5/5) + log (1 + u)| ≤ (-u)^5/(1 + u)   (up to normalisation)
  have hpos : 0 < 1 + u := by linarith
  have htail : (-u) ^ 5 / (1 + u) ≤ 2 * (-u) ^ 5 := by
    rw [div_le_iff₀ hpos]
    have : 0 ≤ (-u) ^ 5 := pow_nonneg (by linarith) 5
    nlinarith
  have hu2 : 0 ≤ u ^ 2 := by positivity
  have hcube : -u ^ 3 ≤ u ^ 2 / 2 := by nlinarith
  have hfour : u ^ 4 ≤ u ^ 2 / 4 := by nlinarith
  have hfive : -u ^ 5 ≤ u ^ 2 / 8 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- Combined: `|log(1+u) − u| ≤ u²` for `u ≥ −1/2`. -/
theorem abs_log_one_add_sub_le_sq (u : ℝ) (hu : -1/2 ≤ u) : |log (1 + u) - u| ≤ u ^ 2 := by
  rcases le_or_gt 0 u with h | h
  · exact abs_log_one_add_sub_le_sq_of_nonneg u h
  · exact abs_log_one_add_sub_le_sq_of_nonpos u hu h.le

/-- `|log(1+x)| ≤ |x|/(1 − e)` for `|x| ≤ e < 1`. -/
theorem abs_log_one_add_le {x e : ℝ} (hx : |x| ≤ e) (he : e < 1) :
    |Real.log (1 + x)| ≤ |x| / (1 - e) := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add, abs_neg, pow_one] at h
  refine h.trans (div_le_div_of_nonneg_left (abs_nonneg x) (by linarith : (0:ℝ) < 1 - e)
    (by linarith : 1 - e ≤ 1 - |x|))

end Rqc

end AbsLogBounds

section CubicLowerBound

open Real Finset BigOperators Set

namespace Rqc.LogTaylor

/-- Auxiliary function `cubicRemainder s x = log(1+x) − x + x²/2 + s·x³/(3(1 − s x))`.
`s = 1` is used on `[0,1)`, `s = -1` on `(-1,0]`. -/
noncomputable def cubicRemainder (s x : ℝ) : ℝ :=
  log (1 + x) - x + x ^ 2 / 2 + s * x ^ 3 / (3 * (1 - s * x))

lemma cubicRemainder_zero (s : ℝ) : cubicRemainder s 0 = 0 := by simp [cubicRemainder]

lemma cubicRemainder_hasDerivAt (s x : ℝ) (h1 : 1 + x ≠ 0) (h2 : 1 - s * x ≠ 0) :
    HasDerivAt (cubicRemainder s)
      (x ^ 2 / (1 + x) + (3 * s * x ^ 2 * (1 - s * x) + s ^ 2 * x ^ 3) / (3 * (1 - s * x) ^ 2)) x := by
  have hlog : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x :=
    ((hasDerivAt_id x).const_add 1).log h1
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have hcube : HasDerivAt (fun y : ℝ => s * y ^ 3) (s * (((3 : ℕ) : ℝ) * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul s
  have hden : HasDerivAt (fun y : ℝ => 3 * (1 - s * y)) (3 * (-(s * 1))) x :=
    (((hasDerivAt_id x).const_mul s).const_sub 1).const_mul 3
  have hfrac := hcube.div hden (mul_ne_zero (by norm_num) h2)
  have hall := ((hlog.sub (hasDerivAt_id x)).add hsq).add hfrac
  have hfun : cubicRemainder s = ((fun y : ℝ => log (1 + y)) - id) + (fun y : ℝ => y ^ 2 / 2)
      + (fun y : ℝ => s * y ^ 3) / (fun y : ℝ => 3 * (1 - s * y)) := by
    funext y; simp [cubicRemainder]
  rw [hfun]
  refine hall.congr_deriv ?_
  push_cast
  field_simp
  ring

lemma cubicRemainder_one_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ cubicRemainder 1 x := by
  have hmono : MonotoneOn (cubicRemainder 1) (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun y => y ^ 2 / (1 + y) + (3 * 1 * y ^ 2 * (1 - 1 * y) + 1 ^ 2 * y ^ 3) / (3 * (1 - 1 * y) ^ 2))
      ?_ ?_ ?_
    · intro y hy
      exact (cubicRemainder_hasDerivAt 1 y (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro y hy
      exact (cubicRemainder_hasDerivAt 1 y (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
    · rw [interior_Ico]
      intro y hy
      have hy0 : 0 < y := hy.1
      have hy1 : y < 1 := hy.2
      apply add_nonneg
      · exact div_nonneg (by positivity) (by linarith)
      · apply div_nonneg
        · nlinarith [sq_nonneg y, mul_pos hy0 hy0]
        · positivity
  have := hmono (left_mem_Ico.2 one_pos) ⟨hx0, hx1⟩ hx0
  rwa [cubicRemainder_zero] at this

lemma cubicRemainder_neg_one_nonneg (x : ℝ) (hx0 : x ≤ 0) (hx1 : -1 < x) : 0 ≤ cubicRemainder (-1) x := by
  have hanti : AntitoneOn (cubicRemainder (-1)) (Ioc (-1) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
      (f' := fun y => y ^ 2 / (1 + y) + (3 * (-1) * y ^ 2 * (1 - (-1) * y) + (-1) ^ 2 * y ^ 3) / (3 * (1 - (-1) * y) ^ 2))
      ?_ ?_ ?_
    · intro y hy
      exact (cubicRemainder_hasDerivAt (-1) y (by linarith [hy.1]) (by linarith [hy.1])).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro y hy
      exact (cubicRemainder_hasDerivAt (-1) y (by linarith [hy.1]) (by linarith [hy.1])).hasDerivWithinAt
    · rw [interior_Ioc]
      intro y hy
      have hy0 : y < 0 := hy.2
      have hy1 : -1 < y := hy.1
      have hpos : 0 < 1 + y := by linarith
      have hne : 1 + y ≠ 0 := hpos.ne'
      have e1 : (1 : ℝ) - (-1) * y = 1 + y := by ring
      have hEq : y ^ 2 / (1 + y) + (3 * (-1) * y ^ 2 * (1 + y) + (-1) ^ 2 * y ^ 3) / (3 * (1 + y) ^ 2)
          = y ^ 3 / (3 * (1 + y) ^ 2) := by
        field_simp
        ring
      show y ^ 2 / (1 + y) + (3 * (-1) * y ^ 2 * (1 - (-1) * y) + (-1) ^ 2 * y ^ 3) / (3 * (1 - (-1) * y) ^ 2) ≤ 0
      rw [e1, hEq]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [sq_nonneg y]
      · positivity
  have := hanti ⟨hx1, hx0⟩ (right_mem_Ioc.2 (by norm_num)) hx0
  rwa [cubicRemainder_zero] at this

end Rqc.LogTaylor

open Rqc.LogTaylor

namespace Rqc

/-- Pointwise: `log(1+x) ≥ x − x²/2 − |x|³/(3(1−|x|))` for `|x| < 1`. -/
theorem log_one_add_ge_cubic (x : ℝ) (hx : |x| < 1) :
    x - x ^ 2 / 2 - |x| ^ 3 / (3 * (1 - |x|)) ≤ log (1 + x) := by
  rw [abs_lt] at hx
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    have hF := cubicRemainder_one_nonneg x h0 hx.2
    unfold cubicRemainder at hF
    have : (1 : ℝ) * x ^ 3 / (3 * (1 - 1 * x)) = x ^ 3 / (3 * (1 - x)) := by ring_nf
    linarith
  · rw [abs_of_neg h0]
    have hF := cubicRemainder_neg_one_nonneg x h0.le hx.1
    unfold cubicRemainder at hF
    have e1 : (1 : ℝ) - -1 * x = 1 + x := by ring
    have e2 : (1 : ℝ) - -x = 1 + x := by ring
    have h1 : (-1 : ℝ) * x ^ 3 / (3 * (1 - -1 * x)) = -(x ^ 3 / (3 * (1 + x))) := by
      rw [e1]; ring
    have h2 : (-x) ^ 3 / (3 * (1 - -x)) = -(x ^ 3 / (3 * (1 + x))) := by
      rw [e2]; ring
    rw [h2]
    linarith

end Rqc

end CubicLowerBound
