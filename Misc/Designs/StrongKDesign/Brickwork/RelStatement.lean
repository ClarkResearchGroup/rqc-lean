import Designs.Model.PathGapStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Laws
import Results.Strong.Relative
import Misc.Designs.StrongKDesign.StrongRelStatement

/-!
# One-dimensional brickwork against adaptive experiments, with expectation functionals: statement

This file imports only Mathlib (through the Statement files it imports). The proof is in
`Misc/Designs/Architectures/Brickwork/BrickworkRelDesign.lean`.

* `BrickworkRelDesignAdaptive`: after the number of layers of `BrickworkRelDesignAll`, every outcome of every adaptive experiment
  with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value.

Superseded: `BrickworkRelDesignAll` (`Designs/Strong/Relative/BrickworkDesign.lean`) says the same with the definition
`ApproxDesign.IsStrongRelativeDesign`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Adaptive experiments**: after the same number of layers every outcome probability is within a factor `1 ± ε` of
its Haar value. -/
def BrickworkRelDesignAdaptive : Prop :=
  ∀ (q k n s : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, 1 + (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ T →
      StrongRelProbLe (lawAvg (q := q) (chainBrickwork n s T).get) k ε

end StrongKDesign

end
