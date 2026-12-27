import Misc.Designs.Sharpenings.BrickworkSpeedStatement
import Misc.Designs.Sharpenings.SlowestGraph.WordPath

/-!
# Two estimates for the voter chain

Both hold for all pairs of times at once, except with exponentially small probability.

* `growth_event`: the number of active sites grows by at least `(wallSpeed q - r)` times the accumulated weight of the
  boundary, minus `X`.
* `loss_event`: a set `D` of active sites is not lost completely in a time short compared with `|D| / cutW w D`.
-/

open Finset Rqc

noncomputable section

namespace StrongDesign.SlowestGraph

variable {n q : ℕ} {w : Edge n → ℝ}

/-- The potential `exp (- r |A|)` with the multiplier `exp (r (wallSpeed q - r) cutW w A)`. -/
theorem growth_step (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (A : Finset (Fin n)) :
    Real.exp (r * (wallSpeed q - r) * cutW w A) * ∑ x, letterLaw q w x * Real.exp (-(r * (gateStep A x).card)) ≤
      Real.exp (-(r * A.card)) := by
  sorry

theorem growth_event (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (X : ℝ) (T : ℕ) (A : Finset (Fin n)) :
    wordProb (letterLaw q w) T {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
      ((path gateStep A ω b).card : ℝ) + X ≤ (wallSpeed q - r) * ∑ i ∈ Ico a b, cutW w (path gateStep A ω i) +
        (path gateStep A ω a).card} ≤ (T + 1) * Real.exp (-(r * X)) := by
  sorry

/-- The potential `q ^ (-2 |A ∩ D|)` with the multiplier `exp (- cutW w D)`. -/
theorem loss_step (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (D A : Finset (Fin n)) :
    Real.exp (-cutW w D) * ∑ x, letterLaw q w x * (1 / (q : ℝ) ^ 2) ^ (gateStep A x ∩ D).card ≤
      (1 / (q : ℝ) ^ 2) ^ (A ∩ D).card := by
  sorry

theorem loss_event (hq : 2 ≤ q) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (D : Finset (Fin n)) (X : ℝ) (T : ℕ)
    (A : Finset (Fin n)) :
    wordProb (letterLaw q w) T {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧ D ⊆ path gateStep A ω a ∧
      Disjoint D (path gateStep A ω b) ∧ X ≤ D.card - cutW w D * ((b : ℝ) - a)} ≤ (T + 1) * Real.exp (-X) := by
  sorry

end StrongDesign.SlowestGraph

end
