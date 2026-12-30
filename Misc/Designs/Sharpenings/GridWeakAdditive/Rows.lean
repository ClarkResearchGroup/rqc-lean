import Misc.Designs.Sharpenings.GridWeakAdditive.HalfPlane

/-!
# Lines of a plane behave independently

* `run_rows`, `run_cols`: layers that act only on the first coordinate treat the rows of a set as independent, for functions
  that are products over the rows; the same for the columns.
* `run_le_of_closed`: to compare two functions after some layers, it is enough to compare them on the sets that are closed
  under the last layer and have a property that the layers keep.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run cf)

/-- **Rows are independent** under layers that act on the first coordinate. -/
theorem run_rows (c : ℝ) (ps : List (ℤ → ℤ)) (f : Finset ℤ → ℝ) (hf : f ∅ = 1) (A : Finset (ℤ × ℤ)) :
    run c (ps.map fun g (z : ℤ × ℤ) => (g z.1, z.2)) (fun B => ∏ y ∈ B.image Prod.snd, f (row B y)) A =
      ∏ y ∈ A.image Prod.snd, run c ps f (row A y) := by
  sorry

/-- **Columns are independent** under layers that act on the second coordinate. -/
theorem run_cols (c : ℝ) (ps : List (ℤ → ℤ)) (f : Finset ℤ → ℝ) (hf : f ∅ = 1) (A : Finset (ℤ × ℤ)) :
    run c (ps.map fun g (z : ℤ × ℤ) => (z.1, g z.2)) (fun B => ∏ x ∈ B.image Prod.fst, f (col B x)) A =
      ∏ x ∈ A.image Prod.fst, run c ps f (col A x) := by
  sorry

/-- **Comparison on the sets that occur.** `I` is a property that every layer keeps. -/
theorem run_le_of_closed {V : Type} [DecidableEq V] {c : ℝ} (hc : 0 ≤ c) (ps : List (V → V)) (p : V → V)
    (hp : ∀ x, p (p x) = x) (I : Finset V → Prop)
    (hI : ∀ g ∈ ps ++ [p], ∀ A S : Finset V, I A → S ⊆ cf g A → I ((A \ cf g A) ∪ S ∪ S.image g)) {f g : Finset V → ℝ}
    (h : ∀ A, I A → (∀ x ∈ A, p x ∈ A) → f A ≤ g A) {A : Finset V} (hA : I A) :
    run c (ps ++ [p]) f A ≤ run c (ps ++ [p]) g A := by
  sorry

end StrongDesign.GridAdditive.Side

end
