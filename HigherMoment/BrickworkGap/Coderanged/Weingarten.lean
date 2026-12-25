import BrickworkGap.Coderanged.Statement
import RqcLean.Matrix.Positive.PseudoInverse

/-!
# The Weingarten matrix: existence, uniqueness, and the invertible case

Statement.lean characterizes the (pseudo-normalized) Weingarten matrix as the Moore–Penrose
pseudo-inverse of the Gram matrix `gram1 q t`, via the four Penrose equations (`IsWeingarten`).
This file proves that such a matrix exists and is unique (`weingartenExistsUnique`), and that it is
the ordinary inverse when the Gram matrix is invertible (`isWeingarten_iff_of_isUnit`,
`isWeingarten_inv`), from the general pseudo-inverse facts of the core (`RqcLean/Matrix/Positive/PseudoInverse.lean`:
`Rqc.penrose_unique`, `Rqc.penrose_exists_of_isHermitian`, `Rqc.isPenroseInverse_inv`). These serve the hypotheses `IsWeingarten` of Lemma 59, Theorem 34 and
Corollary 33, and `WeingartenInv`.
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

/-- The Weingarten matrix exists and is unique: this is `WeingartenExistsUnique`. -/
theorem weingartenExistsUnique : WeingartenExistsUnique := by
  intro q t
  obtain ⟨W, hW⟩ := Rqc.penrose_exists_of_isHermitian (Matrix.isHermitian_gram ℂ (permState q t))
  exact ⟨W, hW, fun W' hW' => Rqc.penrose_unique _ W' W hW' hW⟩

/-- If the Gram matrix is invertible, its inverse satisfies the Penrose equations. -/
theorem isWeingarten_inv {q t : ℕ} (h : IsUnit (gram1 q t)) :
    IsWeingarten q t (gram1 q t)⁻¹ :=
  Rqc.isPenroseInverse_inv h

/-- If the Gram matrix is invertible, the Weingarten matrix is its inverse. -/
theorem isWeingarten_iff_of_isUnit {q t : ℕ} (h : IsUnit (gram1 q t))
    (W : Matrix (Perm (Fin t)) (Perm (Fin t)) ℂ) :
    IsWeingarten q t W ↔ W = (gram1 q t)⁻¹ :=
  Rqc.isPenroseInverse_iff_of_isUnit h W

end BrickworkGap
