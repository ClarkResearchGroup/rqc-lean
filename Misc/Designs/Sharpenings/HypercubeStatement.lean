import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Misc.Designs.Sharpenings.ExpansionStatement

/-!
# Strong 2-designs on the hypercube from the expansion bound: statements

This file imports only Mathlib (through other Statement files). It sharpens (in the constants, when `q` is large) the
main-line theorem `StrongDesign.TwoDesignHypercube`
(`Results/Strong/Additive/SecondMoments/RandomEdges/Architectures.lean`).

## Main statements

* `StrongDesignHypercube`: `R ≥ 4(1 + m₀)/c (2 log n + log(n/ε))` hypercube blocks (and `R ≥ sameTypeCount`) give
  advantage `≤ ε` for every two-query experiment (the case `h = 1` of `StrongDesignExpansion`).
* `StrongDesignHypercubeMeas`: the same hypotheses give measurable error `≤ ε` (`MeasErrLe`).
-/

noncomputable section

namespace StrongDesign

section TheoremV

open Real

/-- Strong 2-design on the hypercube: `R` hypercube blocks (any order of the dimensions in each),
`R ≥ 4(1 + m₀)/c (2 log n + log(n/ε))` and `R ≥ sameTypeCount n q ε`, `n = 2^d`. -/
def StrongDesignHypercube : Prop :=
  ∀ (d q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (2 ^ d) q α), advantage S Q₁ Q₂ x ≤ ε

end TheoremV

section Meas

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

/-- `StrongDesignHypercube` in measurable error. -/
def StrongDesignHypercubeMeas : Prop :=
  ∀ (d q : ℕ) [NeZero q] (L R : ℕ) (S : Fin L → Edge (2 ^ d)) (ε : ℝ), 1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (fun B => ∃ σ : Equiv.Perm (Fin d), B = hcBlock d σ) →
    4 * (1 + m0U q 1) / cU q 1 * (2 * Real.log ((2 : ℝ) ^ d) + Real.log ((2 : ℝ) ^ d / ε)) ≤ R →
    sameTypeCount (2 ^ d) q ε ≤ R →
    MeasErrLe (q := q) S ε

end Meas

end StrongDesign
