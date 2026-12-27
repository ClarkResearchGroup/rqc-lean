import Designs.Weak.Relative.SecondMoments.Collision.Cone

/-!
# An order of the sites adapted to a connected word

`exists_order`: for every word whose gates connect all sites there is an order `F` of the sites such that the action of
the word on coefficients satisfies `StepBound` with the factor `(2 u y)^⌈m/2⌉`. The order is the depth-first order of a
spanning tree of the graph of the sites and gates of the word.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ} {q : ℝ}

theorem exists_order (hq : 1 < q) (W : List (Gate n)) (hW : ConnectedWord W) :
    ∃ F : List (Fin n), IsOrder F ∧ ∀ y : ℝ, 1 ≤ y → 2 * moveRate q * y ≤ 1 →
      StepBound F y (fun m => (2 * moveRate q * y) ^ ((m + 1) / 2)) (setAct q W) := by sorry

/-- A connected word costs every transient set a factor `2u`. -/
theorem setAct_transient_le (hq : 1 < q) (W : List (Gate n)) (hW : ConnectedWord W) {c : Finset (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hc : ∀ A, c A ≤ if Transient A then M else 0) (A : Finset (Fin n)) :
    setAct q W c A ≤ if Transient A then 2 * moveRate q * M else 0 := by sorry

end BlockEquilibration.Collision

end
