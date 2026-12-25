import Designs.TwoCopies.MeasurableError.Statement
import Misc.Designs.StrongDesign.RandomStrongStatement
import Designs.Model.TwoQueries.DesignStatement
import Designs.TwoCopies.WeightFunction.WeightRandomBlocksStatement
import Designs.Model.TwoQueries.SameTypeTimeStatement
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement

/-!
# Superseded strong 2-designs in measurable error: statements

This file imports only Mathlib (through the Statement files of `StrongDesign`). It holds the part of
`Designs/TwoCopies/MeasurableError/Statement.lean` that was superseded, together with
`StrongDesignRandomEdgeDeg` (`Misc/Designs/StrongDesign/RandomStrongStatement.lean`). The proof is in
`Misc/Designs/StrongDesign/ProofMeasurable.lean`.

## Main statements

* `StrongDesignRandomEdgeDegMeas`: the hypotheses of `StrongDesignRandomEdgeDeg` give measurable error `≤ ε`
  (`annMeasErr`) for every two-query comb.
* `StrongDesignRandomEdgeMeas`, `StrongDesignTheoremMeas`: the hypotheses of `StrongDesignRandomEdge`
  (`Misc/Designs/StrongDesign/RandomEdge/StrongStatement.lean`) and `StrongDesignTheorem`
  (`Misc/Designs/StrongDesign/StrongStatement.lean`) give measurable error `≤ ε`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

/-- `StrongDesignRandomEdgeDeg` in measurable error. -/
def StrongDesignRandomEdgeDegMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Edge n → ℝ) (Δ : ℕ) (lam wmin ε : ℝ),
    2 ≤ q → 2 ≤ n → G.Connected → IsSampling G w → (∀ v, G.degree v ≤ Δ) → 1 ≤ lam → (Δ : ℝ) - 1 < lam →
    lam < (q : ℝ) ^ 2 → 0 < wmin → (∀ e : Edge n, G.Adj e.1.1 e.1.2 → wmin ≤ w e + w (edgeSwap e)) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    (G.diam * Real.log lam + 2 * Real.log (omegaDeg lam Δ) + Real.log (n / ε)) /
        (cU q lam * kappaB q lam wmin (omegaDeg lam Δ)) ≤ T →
    randSameTimeCut n q wmin ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
      (c : Comb n q α κ Ω), annMeasErr w T Q₁ Q₂ c ≤ ε

/-! ## Strong designs in measurable error -/

/-- `StrongDesignRandomEdge` in measurable error. -/
def StrongDesignRandomEdgeMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (chat ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, randMixedTime n q chat ε ≤ T → randSameTime n q chat ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α κ Ω : Type) [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
      (c : Comb n q α κ Ω), annMeasErr w T Q₁ Q₂ c ≤ ε

/-- `StrongDesignTheorem` in measurable error. -/
def StrongDesignTheoremMeas : Prop :=
  ∀ (n q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge n) (f : ℕ → ℝ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 0 < ε → ε ≤ 1 →
    AdmissibleF n f → HasWindows S R (fun B => IsWindow B ∧ MatchingBound n f B) →
    54 * sigmaF n f + 97 * Real.log ((n : ℝ) ^ 2 / ε) + 510 ≤ R →
    MeasErrLe (q := q) S ε

end StrongDesign
