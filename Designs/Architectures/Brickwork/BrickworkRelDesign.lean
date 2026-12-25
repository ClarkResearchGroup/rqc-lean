import StrongKDesign.Brickwork.RelNorm
import StrongKDesign.StrongRelChannel

/-!
# Strong relative-error `k`-designs from one-dimensional brickwork

`T` alternating layers of brickwork on an open chain of `n ≥ 2` sites, with independent Haar gates on `U(q²)` and
`q ≥ 2`, form a strong `k`-design with two-sided relative error `ε` if `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q`.
The matching lower bound is in `LowerBounds/RelativeDepth/Statement.lean`.

## Proof

By `hsN_chainBrickwork_sub_haarCE_le` the averaged channel of the circuit differs from the global twirl by at most
`exp (− brickRate q (T − 1))` in Hilbert–Schmidt operator norm, in every sector and for every reference. By
`strongRelLe_of_chanList_contraction` the relative error is at most `q^(2nk)` times this, which is at most `ε`.

## Main results

* **`brickworkRelDesign : BrickworkRelDesign`**: the strong `k`-design with relative error `ε`.
* **`brickworkRelDesignAdaptive : BrickworkRelDesignAdaptive`**: the same bound for the outcome probabilities of
  adaptive experiments with at most `k` queries `U, Uᵀ, U†, Ū`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The rate of a layer -/

/-- The rate of a brickwork layer is positive for `q ≥ 2`. -/
theorem brickRate_pos {q : ℕ} (hq : 2 ≤ q) : 0 < brickRate q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith)]
  nlinarith only [hq']

/-- The contraction factor of a brickwork layer is `2 q / (q² + 1) = exp (− brickRate q)`. -/
theorem exp_neg_brickRate {q : ℕ} (hq : 2 ≤ q) :
    Real.exp (-brickRate q) = 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [brickRate, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- For `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q` one has `(2 q / (q² + 1))^(T − 1) q^(2nk) ≤ ε`. -/
theorem brickFactor_pow_mul_le {q k n T : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε)
    (hT : 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ T) :
    (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (T - 1) * ((q : ℝ) ^ (k * n) * (q : ℝ) ^ (k * n)) ≤ ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hT1 : (T : ℝ) ≤ ((T - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ T - 1 + 1)
  have h : (2 * n * k * Real.log q + Real.log (1 / ε)) / brickRate q ≤ ((T - 1 : ℕ) : ℝ) := by linarith
  rw [div_le_iff₀ (brickRate_pos hq), one_div, Real.log_inv] at h
  have hp : (q : ℝ) ^ (k * n) = Real.exp (((k * n : ℕ) : ℝ) * Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq']
  rw [← exp_neg_brickRate hq, ← Real.exp_nat_mul, hp, ← Real.exp_add, ← Real.exp_add]
  refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hε).le
  push_cast
  linarith

/-! ## The strong design -/

/-- **Strong relative-error `k`-designs from one-dimensional brickwork**: `T` alternating layers on an open chain of
`n ≥ 2` sites form a strong `k`-design with relative error `ε` if
`T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q`. -/
theorem brickworkRelDesign : BrickworkRelDesign := by
  intro q k n s ε hq hn hε T hT
  exact strongRelLe_of_chanList_contraction (by omega) (by positivity) (chainBrickwork n s T)
    (fun p p' _ X => hsN_chainBrickwork_sub_haarCE_le p p' _ hq hn s T X) (brickFactor_pow_mul_le hq hε hT)

/-- **Adaptive experiments**: after `1 + (2 n k log q + log (1/ε)) / brickRate q` layers of brickwork, every outcome of
every adaptive experiment with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar
value. -/
theorem brickworkRelDesignAdaptive : BrickworkRelDesignAdaptive := fun q k n s ε hq hn hε T hT =>
  strongRelProbLe_of_circuitAvgC (brickworkRelDesign q k n s ε hq hn hε T hT)

end StrongKDesign

end
