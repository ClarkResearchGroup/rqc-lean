import StrongKDesign.Brickwork.RelNorm
import StrongKDesign.StrongRelChannel
import StrongKDesign.StrongRelLower

/-!
# Strong relative-error `k`-designs from one-dimensional brickwork

`T` alternating layers of brickwork on an open chain of `n ≥ 2` sites, with independent Haar gates on `U(q²)`, `q ≥ 2`,
form a strong `k`-design with two-sided relative error `ε` if `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q`. For
`k ≥ 2` and `ε ≤ 1` this requires `T ≥ n / 2`, so the depth is linear in `n` for fixed `q`, `k` and `ε`.

## Proof

By `hsN_chainBrickwork_sub_haarCE_le` the averaged channel of the circuit differs from the global twirl by at most
`exp (− brickRate q (T − 1))` in Hilbert–Schmidt operator norm, in every sector and for every reference. By
`strongRelLe_of_chanList_contraction` the relative error is at most `q^(2nk)` times this, which is at most `ε`. The
lower bound is `strongRelDepthHalf` for the deterministic schedule `chainBrickwork n s T`, which consists of `T` layers
of disjoint gates.

## Main results

* **`brickworkRelDesign : BrickworkRelDesign`**: the strong `k`-design with relative error `ε`.
* **`brickworkRelDesignAdaptive : BrickworkRelDesignAdaptive`**: the same bound for the outcome probabilities of
  adaptive experiments with at most `k` queries `U, Uᵀ, U†, Ū`.
* **`brickworkRelOrder : BrickworkRelOrder`**: the depth bounds from both sides.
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

/-! ## The order of the depth -/

/-- The expectation over a deterministic schedule is the expectation over the gates of its circuit. -/
theorem scheduleAvgC_fixed {n : ℕ} (q : ℕ) (l : List (Edge n)) :
    scheduleAvgC q (RandomSchedule.fixed l) = circuitAvgC q l := by
  funext F
  change ∑ _ω : Unit, ((1 : ℝ) : ℂ) * ∫ g, F (circuit l.get g) ∂gateMeasure q l.length =
    ∫ g, F (circuit l.get g) ∂gateMeasure q l.length
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, Complex.ofReal_one, one_mul]

/-- **Linear depth from both sides**: for `k ≥ 2` and `0 < ε ≤ 1`, `T` layers of brickwork have strong relative error
`ε` at order `k` only if `T ≥ n / 2`, and always if `T ≥ 1 + (2 n k log q + log (1/ε)) / brickRate q`. -/
theorem brickworkRelOrder : BrickworkRelOrder := by
  intro q k n s ε hq hk hn hε hε1
  refine ⟨fun T h => ?_, brickworkRelDesign q k n s ε hq hn hε⟩
  rw [← scheduleAvgC_fixed] at h
  exact strongRelDepthHalf n q k T ε (RandomSchedule.fixed (chainBrickwork n s T)) hn hq hk hε1
    (fun _ => isLayered_chainBrickwork n s T) h

end StrongKDesign

end
