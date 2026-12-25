import Designs.TwoCopies.MeasurableError.Statement

/-!
# Any architecture with connected windows: the sharper window count (statements)

This file imports only Mathlib (through the Statement files of `StrongDesign`). It sharpens the main-line theorem
`StrongDesign.StrongDesignUniversal` (`Results/Strong/Additive/SecondMoments/Criteria.lean`, about
`11.6 n + 26 log (2n/ε)` windows, from `wallBlocks`) to `3.11 (n − 2) + 4.49 log (n/ε)` windows, by a
separate proof (Theorem 3a route).

## Main statements

* `StrongDesignUniversalSharp`, `StrongDesignUniversalSharpMeas`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- Strong 2-design for any architecture (Theorem 3a route): `R ≥ 3.11 (n − 2) + 4.49 log(n/ε)` and
`R ≥ sameTypeCount n q ε` windows give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignUniversalSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R → sameTypeCount n q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- `StrongDesignUniversalSharp` in measurable error. -/
def StrongDesignUniversalSharpMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R IsWindow → 3.11 * (n - 2 : ℝ) + 4.49 * Real.log (n / ε) ≤ R → sameTypeCount n q ε ≤ R →
    MeasErrLe (q := q) S ε

end StrongDesign
