import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Euler–Maclaurin formula on `[0,1]` with two Bernoulli terms

For `f ∈ C⁴[0,1]` and `n ≥ 1` the sum `(1/n) Σ_{i=1}^n f(i/n)` equals
`∫_0^1 f + (f(1) − f(0))/(2n) + (f'(1) − f'(0))/(12n²) − (f'''(1) − f'''(0))/(720 n⁴) + R`
with `|R| ≤ (1/720) n⁻⁴ ∫_0^1 |f⁗|`.

* `scaledBernoulli1..4`: the scaled Bernoulli polynomials `B_k(s)/k!` and their derivative chain;
* `euler_maclaurin_eq`: the identity, with the remainder `EMrem f4 n` written as an explicit integral;
* `euler_maclaurin_bound`: `|EMrem f4 n| ≤ (1/720) n⁻⁴ ∫_0^1 |f4|`;
* `sum_Icc_one_eq_sum_range`, `sum_shift`: reindexing of the node sums.
-/

open Real Finset MeasureTheory

noncomputable section

namespace Rqc.EulerMaclaurin

/-! ## The scaled Bernoulli polynomials and the formula

For `f ∈ C⁴[0,1]` and `n ≥ 1`,
`(1/n) Σ_{i=1}^n f(i/n) = ∫_0^1 f + (f(1) − f(0))/(2n) + (f'(1) − f'(0))/(12n²)
    − (f'''(1) − f'''(0))/(720 n⁴) + R`,  `|R| ≤ (1/720) n⁻⁴ ∫_0^1 |f⁗|`.

Proof: on each `[i/n, (i+1)/n]` the function
`Φ = f·hP₁ − f'·h²P₂ + f''·h³P₃ − f'''·h⁴P₄` (with `P_k(s) = B_k(s)/k!` evaluated at `s = nx − i`,
`h = 1/n`) has derivative `f − h⁴ f⁗ P₄`, so one application of the fundamental theorem of
calculus per subinterval gives the identity; summing telescopes.  The bound uses
`|P₄(s)| ≤ |B₄|/4! = 1/720` on `[0,1]`. -/

/-- `P₁(s) = B₁(s) = s − 1/2`. -/
def scaledBernoulli1 (s : ℝ) : ℝ := s - 1 / 2
/-- `P₂(s) = B₂(s)/2! = (s² − s + 1/6)/2`. -/
def scaledBernoulli2 (s : ℝ) : ℝ := (s ^ 2 - s + 1 / 6) / 2
/-- `P₃(s) = B₃(s)/3! = (s³ − 3s²/2 + s/2)/6`. -/
def scaledBernoulli3 (s : ℝ) : ℝ := (s ^ 3 - 3 / 2 * s ^ 2 + s / 2) / 6
/-- `P₄(s) = B₄(s)/4! = (s⁴ − 2s³ + s² − 1/30)/24`. -/
def scaledBernoulli4 (s : ℝ) : ℝ := (s ^ 4 - 2 * s ^ 3 + s ^ 2 - 1 / 30) / 24

lemma hasDerivAt_scaledBernoulli1 (s : ℝ) : HasDerivAt scaledBernoulli1 1 s := by
  unfold scaledBernoulli1; exact (hasDerivAt_id s).sub_const (1 / 2)

lemma hasDerivAt_scaledBernoulli2 (s : ℝ) : HasDerivAt scaledBernoulli2 (scaledBernoulli1 s) s := by
  unfold scaledBernoulli2 scaledBernoulli1
  have := (((hasDerivAt_pow 2 s).sub (hasDerivAt_id s)).add_const (1 / 6)).div_const 2
  exact this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma hasDerivAt_scaledBernoulli3 (s : ℝ) : HasDerivAt scaledBernoulli3 (scaledBernoulli2 s) s := by
  unfold scaledBernoulli3 scaledBernoulli2
  have := (((hasDerivAt_pow 3 s).sub ((hasDerivAt_pow 2 s).const_mul (3 / 2))).add
    ((hasDerivAt_id s).div_const 2)).div_const 6
  exact this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma hasDerivAt_scaledBernoulli4 (s : ℝ) : HasDerivAt scaledBernoulli4 (scaledBernoulli3 s) s := by
  unfold scaledBernoulli4 scaledBernoulli3
  have := ((((hasDerivAt_pow 4 s).sub ((hasDerivAt_pow 3 s).const_mul 2)).add
    (hasDerivAt_pow 2 s)).sub_const (1 / 30)).div_const 24
  exact this.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma scaledBernoulli1_zero : scaledBernoulli1 0 = -1 / 2 := by norm_num [scaledBernoulli1]
lemma scaledBernoulli1_one : scaledBernoulli1 1 = 1 / 2 := by norm_num [scaledBernoulli1]
lemma scaledBernoulli2_zero : scaledBernoulli2 0 = 1 / 12 := by norm_num [scaledBernoulli2]
lemma scaledBernoulli2_one : scaledBernoulli2 1 = 1 / 12 := by norm_num [scaledBernoulli2]
lemma scaledBernoulli3_zero : scaledBernoulli3 0 = 0 := by norm_num [scaledBernoulli3]
lemma scaledBernoulli3_one : scaledBernoulli3 1 = 0 := by norm_num [scaledBernoulli3]
lemma scaledBernoulli4_zero : scaledBernoulli4 0 = -1 / 720 := by norm_num [scaledBernoulli4]
lemma scaledBernoulli4_one : scaledBernoulli4 1 = -1 / 720 := by norm_num [scaledBernoulli4]

/-- `|B₄(s)|/4! ≤ |B₄|/4! = 1/720` on `[0,1]` (since `B₄(s) = s²(1−s)² − 1/30`). -/
lemma abs_scaledBernoulli4_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |scaledBernoulli4 s| ≤ 1 / 720 := by
  unfold scaledBernoulli4
  have hp : 0 ≤ s * (1 - s) := mul_nonneg h0 (by linarith)
  have hp' : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hsq : (s * (1 - s)) ^ 2 ≤ 1 / 16 := by nlinarith
  have hid : s ^ 4 - 2 * s ^ 3 + s ^ 2 = (s * (1 - s)) ^ 2 := by ring
  rw [hid, abs_le]
  constructor <;> nlinarith [sq_nonneg (s * (1 - s))]

/-- The nodes `i/n`. -/
def gridPoint (n i : ℕ) : ℝ := (i : ℝ) / n

lemma gridPoint_zero (n : ℕ) : gridPoint n 0 = 0 := by simp [gridPoint]
lemma gridPoint_self {n : ℕ} (hn : 1 ≤ n) : gridPoint n n = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [gridPoint, this]

/-- The function whose derivative is `f − h⁴ f⁗ P₄(nx − i)` on the `i`-th subinterval. -/
def emPrimitive (f f1 f2 f3 : ℝ → ℝ) (n i : ℕ) (x : ℝ) : ℝ :=
  f x * (1 / n * scaledBernoulli1 (n * x - i)) - f1 x * ((1 / n) ^ 2 * scaledBernoulli2 (n * x - i))
    + f2 x * ((1 / n) ^ 3 * scaledBernoulli3 (n * x - i)) - f3 x * ((1 / n) ^ 4 * scaledBernoulli4 (n * x - i))

section EM

variable {f f1 f2 f3 f4 : ℝ → ℝ} {n : ℕ}
  (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f1 x) x)
  (hf1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f1 (f2 x) x)
  (hf2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f2 (f3 x) x)
  (hf3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f3 (f4 x) x)
  (hf4 : ContinuousOn f4 (Set.Icc 0 1))

include hf hf1 hf2 hf3 in
lemma hasDerivAt_emPrimitive (hn : (n : ℝ) ≠ 0) (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (emPrimitive f f1 f2 f3 n i) (f x - (1 / n) ^ 4 * (f4 x * scaledBernoulli4 (n * x - i))) x := by
  have haff : HasDerivAt (fun x : ℝ => (n : ℝ) * x - i) n x :=
    (((hasDerivAt_id x).const_mul (n : ℝ)).sub_const (i : ℝ)).congr_deriv (mul_one _)
  have h1 := ((hasDerivAt_scaledBernoulli1 _).comp x haff).const_mul (1 / (n : ℝ))
  have h2 := ((hasDerivAt_scaledBernoulli2 _).comp x haff).const_mul ((1 / (n : ℝ)) ^ 2)
  have h3 := ((hasDerivAt_scaledBernoulli3 _).comp x haff).const_mul ((1 / (n : ℝ)) ^ 3)
  have h4 := ((hasDerivAt_scaledBernoulli4 _).comp x haff).const_mul ((1 / (n : ℝ)) ^ 4)
  have := ((((hf x hx).mul h1).sub ((hf1 x hx).mul h2)).add ((hf2 x hx).mul h3)).sub
    ((hf3 x hx).mul h4)
  unfold emPrimitive
  refine this.congr_deriv ?_
  simp only [Function.comp_def]
  field_simp
  ring

lemma continuous_scaledBernoulli4_affine (n i : ℕ) : Continuous (fun x : ℝ => scaledBernoulli4 (n * x - i)) := by
  unfold scaledBernoulli4; fun_prop

include hf hf1 hf2 hf3 hf4 in
/-- The Euler–Maclaurin identity on one subinterval `[i/n, (i+1)/n]`. -/
lemma em_interval (hn : 1 ≤ n) {i : ℕ} (hi : i < n) :
    ∫ x in gridPoint n i..gridPoint n (i + 1), f x
      = 1 / n * (f (gridPoint n i) + f (gridPoint n (i + 1))) / 2
        - (1 / n) ^ 2 * (f1 (gridPoint n (i + 1)) - f1 (gridPoint n i)) / 12
        + (1 / n) ^ 4 * (f3 (gridPoint n (i + 1)) - f3 (gridPoint n i)) / 720
        + (1 / n) ^ 4 * ∫ x in gridPoint n i..gridPoint n (i + 1), f4 x * scaledBernoulli4 (n * x - i) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hab : gridPoint n i ≤ gridPoint n (i + 1) := by
    unfold gridPoint; push_cast
    apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have ha0 : 0 ≤ gridPoint n i := by unfold gridPoint; positivity
  have hb1 : gridPoint n (i + 1) ≤ 1 := by
    unfold gridPoint; rw [div_le_one hnpos]; exact_mod_cast hi
  have hsub : Set.uIcc (gridPoint n i) (gridPoint n (i + 1)) ⊆ Set.Icc 0 1 := by
    rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha0 hb1
  have hfc : ContinuousOn f (Set.Icc 0 1) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable f volume (gridPoint n i) (gridPoint n (i + 1)) :=
    (hfc.mono hsub).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x => f4 x * scaledBernoulli4 (n * x - i)) volume (gridPoint n i) (gridPoint n (i + 1)) :=
    ((hf4.mul (continuous_scaledBernoulli4_affine n i).continuousOn).mono hsub).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := emPrimitive f f1 f2 f3 n i) (f' := fun x => f x - (1 / n) ^ 4 * (f4 x * scaledBernoulli4 (n * x - i)))
    (fun x hx => hasDerivAt_emPrimitive hf hf1 hf2 hf3 hn0 i (hsub hx)) (hint1.sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul] at hFTC
  have hb' : (n : ℝ) * gridPoint n (i + 1) - i = 1 := by unfold gridPoint; push_cast; field_simp; ring
  have ha' : (n : ℝ) * gridPoint n i - i = 0 := by unfold gridPoint; field_simp; ring
  have hΦb : emPrimitive f f1 f2 f3 n i (gridPoint n (i + 1))
      = f (gridPoint n (i + 1)) * (1 / n * (1 / 2)) - f1 (gridPoint n (i + 1)) * ((1 / n) ^ 2 * (1 / 12))
        + f2 (gridPoint n (i + 1)) * ((1 / n) ^ 3 * 0)
        - f3 (gridPoint n (i + 1)) * ((1 / n) ^ 4 * (-1 / 720)) := by
    simp only [emPrimitive, hb', scaledBernoulli1_one, scaledBernoulli2_one, scaledBernoulli3_one, scaledBernoulli4_one]
  have hΦa : emPrimitive f f1 f2 f3 n i (gridPoint n i)
      = f (gridPoint n i) * (1 / n * (-1 / 2)) - f1 (gridPoint n i) * ((1 / n) ^ 2 * (1 / 12))
        + f2 (gridPoint n i) * ((1 / n) ^ 3 * 0)
        - f3 (gridPoint n i) * ((1 / n) ^ 4 * (-1 / 720)) := by
    simp only [emPrimitive, ha', scaledBernoulli1_zero, scaledBernoulli2_zero, scaledBernoulli3_zero, scaledBernoulli4_zero]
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
  -(1 / n) ^ 4 * ∑ i ∈ range n, ∫ x in gridPoint n i..gridPoint n (i + 1), f4 x * scaledBernoulli4 (n * x - i)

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
  have hsplit : ∫ x in (0 : ℝ)..1, f x = ∑ i ∈ range n, ∫ x in gridPoint n i..gridPoint n (i + 1), f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => ?_), gridPoint_zero, gridPoint_self hn]
    have hsub : Set.uIcc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Set.Icc 0 1 := by
      have hab : gridPoint n k ≤ gridPoint n (k + 1) := by
        unfold gridPoint; push_cast
        apply div_le_div_of_nonneg_right _ hnpos.le; linarith
      rw [Set.uIcc_of_le hab]
      apply Set.Icc_subset_Icc (by unfold gridPoint; positivity)
      unfold gridPoint; rw [div_le_one hnpos]; exact_mod_cast hk
    exact (hfc.mono hsub).intervalIntegrable
  rw [hsplit, sum_congr rfl (fun i hi => em_interval hf hf1 hf2 hf3 hf4 hn (mem_range.mp hi))]
  -- the sum over the nodes
  have hS : ∑ i ∈ Icc 1 n, f (i / n) = ∑ i ∈ range n, f (gridPoint n (i + 1)) :=
    sum_Icc_one_eq_sum_range (fun i => f (gridPoint n i)) n
  rw [hS]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, EMrem]
  have e1 := sum_shift (fun i => f (gridPoint n i)) n
  have e2 := sum_shift (fun i => f1 (gridPoint n i)) n
  have e3 := sum_shift (fun i => f3 (gridPoint n i)) n
  simp only [gridPoint_zero, gridPoint_self hn] at e1 e2 e3
  linear_combination (1 / (n : ℝ) / 2) * e1 + ((1 / (n : ℝ)) ^ 2 / 12) * e2
    - ((1 / (n : ℝ)) ^ 4 / 720) * e3

include hf4 in
/-- The remainder bound `|R| ≤ (1/720) n⁻⁴ ∫_0^1 |f⁗|`. -/
theorem euler_maclaurin_bound (hn : 1 ≤ n) :
    |EMrem f4 n| ≤ 1 / 720 / n ^ 4 * ∫ x in (0 : ℝ)..1, |f4 x| := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  -- geometry of the subintervals
  have hab : ∀ k, gridPoint n k ≤ gridPoint n (k + 1) := fun k => by
    unfold gridPoint; push_cast
    apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have hsub : ∀ k < n, Set.uIcc (gridPoint n k) (gridPoint n (k + 1)) ⊆ Set.Icc 0 1 := fun k hk => by
    rw [Set.uIcc_of_le (hab k)]
    apply Set.Icc_subset_Icc (by unfold gridPoint; positivity)
    unfold gridPoint; rw [div_le_one hnpos]; exact_mod_cast hk
  have hint4 : ∀ k < n, IntervalIntegrable (fun x => |f4 x| / 720) volume (gridPoint n k) (gridPoint n (k + 1)) :=
    fun k hk => ((hf4.mono (hsub k hk)).intervalIntegrable.abs).div_const 720
  -- the bound on each subinterval
  have hJ : ∀ k < n, |∫ x in gridPoint n k..gridPoint n (k + 1), f4 x * scaledBernoulli4 (n * x - k)|
      ≤ ∫ x in gridPoint n k..gridPoint n (k + 1), |f4 x| / 720 := fun k hk => by
    refine (intervalIntegral.abs_integral_le_integral_abs (hab k)).trans ?_
    have hintP : IntervalIntegrable (fun x => |f4 x * scaledBernoulli4 (n * x - k)|) volume (gridPoint n k)
        (gridPoint n (k + 1)) :=
      ((hf4.mono (hsub k hk)).mul (continuous_scaledBernoulli4_affine n k).continuousOn).intervalIntegrable.abs
    apply intervalIntegral.integral_mono_on (hab k) hintP (hint4 k hk)
    intro x hx
    have hs0 : 0 ≤ (n : ℝ) * x - k := by
      have := hx.1; unfold gridPoint at this
      rw [div_le_iff₀ hnpos] at this; linarith
    have hs1 : (n : ℝ) * x - k ≤ 1 := by
      have := hx.2; unfold gridPoint at this; push_cast at this
      rw [le_div_iff₀ hnpos] at this; linarith
    rw [abs_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_scaledBernoulli4_le hs0 hs1) (abs_nonneg _)
  -- sum up
  have hsum : ∑ k ∈ range n, ∫ x in gridPoint n k..gridPoint n (k + 1), |f4 x| / 720
      = (∫ x in (0 : ℝ)..1, |f4 x|) / 720 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint4, gridPoint_zero, gridPoint_self hn,
      intervalIntegral.integral_div]
  unfold EMrem
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / n) ^ 4)]
  calc (1 / n) ^ 4 * |∑ k ∈ range n, ∫ x in gridPoint n k..gridPoint n (k + 1), f4 x * scaledBernoulli4 (n * x - k)|
      ≤ (1 / n) ^ 4 * ∑ k ∈ range n, |∫ x in gridPoint n k..gridPoint n (k + 1), f4 x * scaledBernoulli4 (n * x - k)| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ (1 / n) ^ 4 * ∑ k ∈ range n, ∫ x in gridPoint n k..gridPoint n (k + 1), |f4 x| / 720 := by
        gcongr with k hk; exact hJ k (mem_range.mp hk)
    _ = 1 / 720 / n ^ 4 * ∫ x in (0 : ℝ)..1, |f4 x| := by rw [hsum]; ring

end EM

end Rqc.EulerMaclaurin

end
