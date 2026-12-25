import Designs.Model.ErrorStatement
import Designs.Model.TwoQueries.LightConeStatement
import Results.Definitions.Laws

/-!
# Strong `k`-designs from a designed schedule, constant depending on `k`: statement

This file imports only Mathlib (through the Statement files it imports).
The proof is in
`Misc/Designs/Architectures/Sweeps/ChosenDesign.lean`.

* `ChosenDesignGap`: `ChosenDesign` with a constant `C` that may depend on `k`.

Superseded: it follows from `ChosenDesign` (`Results/Strong/Additive/HigherMoments/Sweeps/AnyGraph.lean`),
where the constant does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **The same with a constant that may depend on `k`.** -/
def ChosenDesignGap : Prop :=
  ∀ (q k Δ : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          IsStrongDesign (circuitLaw q S) k ε

end Chosen

end StrongKDesign

end
