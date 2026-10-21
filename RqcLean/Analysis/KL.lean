import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar and finite-sum facts for relative entropy

Natural logarithm, with Mathlib's convention `0 · log 0 = 0`.

* `Rqc.mul_log_div_eq`, `Rqc.mul_log_div_sub`: `x log (x/y) = x (log x − log y)` for `y ≠ 0`;
* `Rqc.mul_klFun_div`: `y · klFun (x/y) = x log (x/y) + y − x` (`InformationTheory.klFun u = u log u + 1 − u`);
* `Rqc.sub_le_mul_log_div`: the pointwise Gibbs inequality `x − y ≤ x log (x/y)` for `x ≥ 0`, `y > 0`, i.e.
  `klFun_nonneg` rescaled (and `Rqc.sub_le_mul_log_sub_log`, the form `x − y ≤ x (log x − log y)`);
* `Rqc.klBern s t = s log (s/t) + (1−s) log ((1−s)/(1−t))`, the Bernoulli relative entropy, and
  `Rqc.klBern_nonneg` (`s ∈ [0,1]`, `t ∈ (0,1)`) and `Rqc.klBern_eq_klFun`
  (`D(s‖t) = t klFun (s/t) + (1−t) klFun ((1−s)/(1−t))`);
* finite Gibbs: `Rqc.sum_sub_le_sum_mul_log_div` and `Rqc.sum_mul_log_div_nonneg`
  (`∑ μ log (μ/ν) ≥ 0` for `μ ≥ 0`, `ν > 0` with equal total mass);
* `Rqc.sum_mul_log_le_log_sum_sq`: `∑ μ log μ ≤ log ∑ μ²` for a probability vector `μ ≥ 0` (zero entries
  allowed; Jensen via `log x ≤ x − 1`).
-/

open Real

namespace Rqc

/-- `x log (x/y) = x (log x − log y)` for `y ≠ 0` (at `x = 0` both sides vanish). -/
theorem mul_log_div_eq {x y : ℝ} (hy : y ≠ 0) : x * log (x / y) = x * (log x - log y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.log_div hx hy]

/-- `x log (x/y) = x log x − x log y` for `y ≠ 0`. -/
theorem mul_log_div_sub {x y : ℝ} (hy : y ≠ 0) : x * log (x / y) = x * log x - x * log y := by
  rw [mul_log_div_eq hy, mul_sub]

/-- `y · klFun (x/y) = x log (x/y) + y − x` for `y ≠ 0`: the bridge to Mathlib's `InformationTheory.klFun`. -/
theorem mul_klFun_div {x y : ℝ} (hy : y ≠ 0) :
    y * InformationTheory.klFun (x / y) = x * log (x / y) + y - x := by
  unfold InformationTheory.klFun
  field_simp

/-- **Pointwise Gibbs inequality.** `x − y ≤ x log (x/y)` for `x ≥ 0`, `y > 0`
(`klFun_nonneg` rescaled by `y`, `u = x/y`). -/
theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * log (x / y) := by
  have h := mul_nonneg hy.le (InformationTheory.klFun_nonneg (div_nonneg hx hy.le))
  rw [mul_klFun_div hy.ne'] at h
  linarith

/-- the Gibbs inequality in the form `x − y ≤ x (log x − log y)` -/
theorem sub_le_mul_log_sub_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * (log x - log y) := by
  rw [← mul_log_div_eq hy.ne']
  exact sub_le_mul_log_div hx hy

/-- the Bernoulli relative entropy `D(s‖t) = s log(s/t) + (1−s) log((1−s)/(1−t))` -/
noncomputable def klBern (s t : ℝ) : ℝ := s * log (s / t) + (1 - s) * log ((1 - s) / (1 - t))

/-- the Bernoulli relative entropy through Mathlib's `klFun`:
`D(s‖t) = t klFun (s/t) + (1−t) klFun ((1−s)/(1−t))` for `t ∈ (0,1)`. -/
theorem klBern_eq_klFun {s t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    klBern s t = t * InformationTheory.klFun (s / t)
      + (1 - t) * InformationTheory.klFun ((1 - s) / (1 - t)) := by
  rw [mul_klFun_div ht.1.ne', mul_klFun_div (sub_pos.2 ht.2).ne']
  unfold klBern
  ring

/-- `D(s‖t) ≥ 0` for `s ∈ [0,1]`, `t ∈ (0,1)`. -/
theorem klBern_nonneg {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ klBern s t := by
  have h1 := sub_le_mul_log_div hs.1 ht.1
  have h2 := sub_le_mul_log_div (sub_nonneg.2 hs.2) (sub_pos.2 ht.2)
  unfold klBern
  linarith

section Finite

variable {α : Type*} [Fintype α]

/-- finite Gibbs: `∑ (μ − ν) ≤ ∑ μ log (μ/ν)` for `μ ≥ 0`, `ν > 0` -/
theorem sum_sub_le_sum_mul_log_div {μ ν : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 < ν x) :
    ∑ x, (μ x - ν x) ≤ ∑ x, μ x * log (μ x / ν x) :=
  Finset.sum_le_sum fun x _ => sub_le_mul_log_div (hμ x) (hν x)

/-- **Gibbs' inequality.** `∑ μ log (μ/ν) ≥ 0` for `μ ≥ 0`, `ν > 0` with `∑ μ = ∑ ν`. -/
theorem sum_mul_log_div_nonneg {μ ν : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 < ν x)
    (hsum : ∑ x, μ x = ∑ x, ν x) : 0 ≤ ∑ x, μ x * log (μ x / ν x) := by
  have h := sum_sub_le_sum_mul_log_div hμ hν
  rw [Finset.sum_sub_distrib, hsum, sub_self] at h
  exact h

/-- a probability vector has positive sum of squares -/
theorem sum_sq_pos_of_sum_eq_one (μ : α → ℝ) (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) :
    0 < ∑ i, μ i ^ 2 := by
  rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (μ i)).eq_or_lt with h | h
  · exfalso
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (μ i)).mp h.symm
    have : ∑ i, μ i = 0 :=
      Finset.sum_eq_zero fun i hi => pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hz i hi)
    linarith
  · exact h

/-- Jensen: `∑ μ log μ ≤ log ∑ μ²` for a probability vector `μ ≥ 0` (zero entries allowed) -/
theorem sum_mul_log_le_log_sum_sq (μ : α → ℝ) (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) :
    ∑ i, μ i * log (μ i) ≤ log (∑ i, μ i ^ 2) := by
  set m := ∑ i, μ i ^ 2 with hm
  have hm0 : 0 < m := sum_sq_pos_of_sum_eq_one μ h0 h1
  have hterm : ∀ i, μ i * log (μ i) - μ i * log m ≤ μ i ^ 2 / m - μ i := by
    intro i
    rcases (h0 i).eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.log_le_sub_one_of_pos (div_pos h hm0)
      rw [Real.log_div h.ne' hm0.ne'] at this
      have e : μ i ^ 2 / m - μ i = μ i * (μ i / m - 1) := by field_simp
      rw [e, ← mul_sub]
      exact mul_le_mul_of_nonneg_left this h.le
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, ← Finset.sum_div, ← hm,
    div_self hm0.ne'] at hs
  linarith

end Finite

end Rqc
