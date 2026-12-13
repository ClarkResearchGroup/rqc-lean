import StrongDesign.MeasurableStatement
import Misc.StrongDesign.RandomStrongStatement

/-!
# Measurable error of strong 2-designs from i.i.d. edges of a bounded-degree graph: statement

This file imports only Mathlib (through the Statement files of `StrongDesign`). It holds the part of
`SecondMoment/StrongDesign/MeasurableStatement.lean` that was superseded, together with
`StrongDesignRandomEdgeDeg` (`Misc/StrongDesign/RandomStrongStatement.lean`). The proof is in
`Misc/StrongDesign/ProofMeasurable.lean`.

## Main statements

* `StrongDesignRandomEdgeDegMeas`: the hypotheses of `StrongDesignRandomEdgeDeg` give measurable error `≤ ε`
  (`annMeasErr`) for every two-query comb.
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

end StrongDesign
