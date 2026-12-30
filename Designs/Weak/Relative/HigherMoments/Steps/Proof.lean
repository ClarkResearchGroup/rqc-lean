import Designs.Weak.Relative.HigherMoments.Merging.LevelRecursion
import Designs.Weak.Relative.HigherMoments.Steps.Law
import Designs.Weak.Relative.HigherMoments.Steps.RunGain
import Results.Weak.Relative.HigherMoments

/-!
# Weak relative-error `k`-designs from independent steps: the proof of `RelIndependentSteps`

## Main results

* `hsN_stepChan_le`: the norm bound with the factor `1 + ε` for a circuit with enough crossing runs.
* **`relIndependentSteps : RelIndependentSteps`** (`Results/Weak/Relative/HigherMoments.lean`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- **The norm bound.** If the first `S` steps contain `K ≥ 3 · 10¹³ log(q) ((k + log n) / h + log(1/ε) / c)` disjoint
crossing runs, then they bring the squared norm of every positive semidefinite matrix on `t ≤ k` copies within the
factor `1 + ε` of its value after the global twirl. -/
theorem hsN_stepChan_le (hq : 2 ≤ q) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {w : ℕ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w i e)
    (h1 : ∀ i, ∑ e, w i e ≤ 1) {c h ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hh : 0 < h)
    (hkn : k ^ 8 ≤ q ^ n ∨ h * min (Real.log (2 * k)) n ≤ c) {s : ℕ → ℕ} (hs : Monotone s) {K S : ℕ} (hS : s K ≤ S)
    (hJ : ∀ j < K, IsCrossingRun k c h w (Finset.Ico (s j) (s (j + 1))))
    (hK : 3 * 10 ^ 13 * Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ K) {t : ℕ} (ht : t ≤ k)
    (α : Type) [Fintype α] [DecidableEq α] {Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hY : Y.PosSemidef) : hsN (stepChan t α w S Y) ≤ (1 + ε) * hsN (haarCE t 0 α Y) := by
  sorry

/-- **Weak relative-error `k`-designs from independent steps**: the proof of `RelIndependentSteps`. -/
theorem relIndependentSteps : RelIndependentSteps := by
  sorry

end StrongKDesign

end
