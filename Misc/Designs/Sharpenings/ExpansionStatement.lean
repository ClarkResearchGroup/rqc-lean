import Designs.TwoCopies.MeasurableError.Statement
import Designs.TwoCopies.ConflictCounts.WallCostStatement

/-!
# Blocks with expansion: statements

This file imports only Mathlib (through the Statement files of `StrongDesign`). It sharpens (in the constants, when
`q` is large) the main-line theorem `StrongDesign.WallBlocks`
(`Designs/TwoCopies/ConflictCounts/BlockCriterionStatement.lean`) for blocks of wall expansion `h`.

## Main statements

* `CorollaryE`: blocks of wall expansion `h` (every orientation and every run of each block from `A` meets at least
  `h min(|A|, n − |A|)` conflicts) give `alpha(S, V) ≤ n² (1 − c h/(4(1 + m₀)))^R`.
* `StrongDesignExpansion`: `R ≥ 4(1 + m₀)/(c h) (2 log n + log(n/ε))` blocks of wall expansion `h > 0` (and
  `R ≥ sameTypeCount`) give advantage `≤ ε` for every two-query experiment.
* `StrongDesignExpansionMeas`: the same in measurable error.
-/

open Real

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- Corollary E (`λ = 1`): blocks of wall expansion `h` give `alpha(S, V) ≤ n² (1 − c h/(4(1 + m₀)))^R`. -/
def CorollaryE : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n)) (h : ℝ)
    (V : Finset (Fin n)),
    2 ≤ q → 2 ≤ n → 0 ≤ h → h ≤ 1 →
    List.ofFn S = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten →
    (∀ (k : Fin R) (A : Finset (Fin n)), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost (Bw k) A : ℝ)) →
    alphaFrom q S V ≤ (n : ℝ) ^ 2 * (1 - cU q 1 * h / (4 * (1 + m0U q 1))) ^ R

/-- Strong 2-design from blocks of wall expansion `h > 0`: `R ≥ 4(1 + m₀)/(c h) (2 log n + log(n/ε))` and
`R ≥ sameTypeCount n q ε` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignExpansion : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (h ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < h → h ≤ 1 →
    0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)) →
    4 * (1 + m0U q 1) / (cU q 1 * h) * (2 * Real.log n + Real.log (n / ε)) ≤ R → sameTypeCount n q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- `StrongDesignExpansion` in measurable error. -/
def StrongDesignExpansionMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (h ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < h → h ≤ 1 →
    0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∀ A : Finset (Fin n), ¬ Absorbed A →
      h * (min A.card (n - A.card) : ℕ) ≤ (wallCost B A : ℝ)) →
    4 * (1 + m0U q 1) / (cU q 1 * h) * (2 * Real.log n + Real.log (n / ε)) ≤ R → sameTypeCount n q ε ≤ R →
    MeasErrLe (q := q) S ε

end StrongDesign
