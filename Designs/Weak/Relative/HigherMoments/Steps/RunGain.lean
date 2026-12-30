import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Steps.CrossingWeight

/-!
# The gain of one run of steps

The steps `a, …, b - 1` form a run that satisfies `IsCrossingRun`. The run lowers exponential bounds on the squared
norms after the twirls of the blocks of a partition `P`.

## Main definitions

* `runPot k h P = Φ(P) / 200000 + h / (2.4 · 10⁹) ∑ cutCap k A`, summed over the blocks `A` of `P`, with `Φ = potPhi`.

## Main results

* `hsN_stepChan_run_le`: a run turns the bound `exp (β + runPot k h P)` into the bound `exp (β + Φ(P) / 200000)`.
* `capGain_stepChan_run`: so a run has the gain `h / (1.2 · 10¹⁰)` in the sense of `CapGain`, for the potential
  `runPot k h`.
* `stepGain_stepChan_run`: a run improves exponential bounds at the rate `c / 12`, for every partition with at least two
  blocks.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The potential before a run: `Φ(P) / 200000` plus `h / (2.4 · 10⁹)` times the sum of `cutCap k A` over the blocks
`A`. -/
def runPot (k : ℕ) (h : ℝ) (P : List (Finset (Fin n))) : ℝ :=
  1 / 200000 * potPhi P + h / (24 * 10 ^ 8) * ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, cutCap k A

theorem runPot_nonneg {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) (P : List (Finset (Fin n))) : 0 ≤ runPot k h P := by
  refine add_nonneg (mul_nonneg (by norm_num) (iter_potPhi_nonneg P))
    (mul_nonneg (div_nonneg hh (by norm_num)) (Finset.sum_nonneg fun A _ => ?_))
  exact le_min (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (log_two_mul_pos hk).le

/-- **A run removes the sum over the blocks from the exponent.** -/
theorem hsN_stepChan_run_le (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h : ℝ} (hh : 0 ≤ h) {a b : ℕ} (hab : a ≤ b)
    (hJ : IsCrossingRun k c h w (Finset.Ico a b)) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) {β N : ℝ} (hN : 0 < N)
    (hY : ∀ P, ValidP P → hsN (partCE t α P (stepChan t α w a Y)) ≤ Real.exp (β + runPot k h P) * N) :
    ∀ P, ValidP P → hsN (partCE t α P (stepChan t α w b Y)) ≤ Real.exp (β + 1 / 200000 * potPhi P) * N := by
  sorry

/-- **The gain of a run for the recursion in the number of copies**: `h / (1.2 · 10¹⁰)`, for the potential
`runPot k h` before and after the run. -/
theorem capGain_stepChan_run (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h : ℝ} (hh : 0 ≤ h) {a b : ℕ} (hab : a ≤ b)
    (hJ : IsCrossingRun k c h w (Finset.Ico a b)) :
    CapGain (q := q) (capLen q k) (h / (12 * 10 ^ 9)) (runPot k h) (runPot k h)
      (fun t α _ _ => stepChan t α w a) fun t α _ _ => stepChan t α w b := by
  sorry

/-- **The gain of a run for partitions with at least two blocks**: the rate `c / 12`. -/
theorem stepGain_stepChan_run (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h : ℝ} (hc : 0 ≤ c) {a b : ℕ} (hab : a ≤ b)
    (hJ : IsCrossingRun k c h w (Finset.Ico a b)) {t : ℕ} (α : Type) [Fintype α] [DecidableEq α]
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    StepGain (c / 12) 2 (fun P => hsN (partCE t α P (stepChan t α w a Y)))
      fun P => hsN (partCE t α P (stepChan t α w b Y)) := by
  sorry

end StrongKDesign

end
