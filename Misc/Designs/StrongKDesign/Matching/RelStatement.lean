import Designs.Model.MatchingStatement
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw
import Misc.Designs.StrongKDesign.StrongRelStatement

/-!
# Independent random matchings against adaptive experiments, with expectation functionals: statement

This file imports only Mathlib (through the Statement files it imports). The proof is in
`Misc/Designs/Architectures/Matchings/Complete/MatchingRelDesign.lean`.

* `MatchingRelDesignAdaptive`: after the number of layers of `MatchingRelDesignAll`, every outcome of every adaptive experiment
  with at most `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value.

Superseded: `MatchingRelDesignAll` (`Designs/Strong/Relative/MatchingDesign.lean`) says the same with the definition
`ApproxDesign.IsStrongRelativeDesign`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Adaptive experiments**: after the same number of layers every outcome probability is within a factor `1 ± ε` of
its Haar value. -/
def MatchingRelDesignAdaptive : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) / Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2) ≤ T →
      StrongRelProbLe (matchLaw n q T) k ε

end StrongKDesign

end
