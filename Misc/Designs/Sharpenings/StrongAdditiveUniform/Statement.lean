import Designs.Model.AllToAllStatement
import Results.Definitions.CoherentDesigns
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random pairs of sites: the coefficient of `n log n` does not depend on `k` (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`).

* `PairsStrongAddSharp`: with `u = 2/(q² + 1)`, `(1 + η) (3/(2 (1 - u))) n log n + C n k log(2k) (k + log(1/ε))` independent Haar
  gates on uniformly random pairs of the `n` sites form a coherent `k`-design with additive error `ε`. The queries may be to
  `U, Uᵀ, U†, Ū`, adaptively and in superposition. The constant `C` depends on `q` and `η > 0` only and is not explicit. For
  qubits the coefficient of `n log n` is `2.5`, for every `k`.

`RandomEdgeAllToAllConstCasc` (`Results/Strong/Additive/HigherMoments/RandomEdges/Architectures.lean`) has order
`n k log(2k) log(2nk/ε)` gates. It is the smaller number when `k` is large compared with `log n`.

The same statement for random perfect matchings is `MatchingStrongAddSharp`
(`Misc/Designs/Sharpenings/MatchingStrongAdditive/Statement.lean`). Both have the same proof.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsCoherentDesign randomEdgeLaw)

/-- **Coherent `k`-designs from random pairs of sites, with a coefficient of `n log n` that does not depend on `k`.** For `q ≥ 2`
and `η > 0` there is a constant `C` such that for all `k, n ≥ 2` and `ε ≤ 1`,
`(1 + η) (3/(2 (1 - 2/(q² + 1)))) n log n + C n k log(2k) (k + log(1/ε))` gates suffice. -/
def PairsStrongAddSharp : Prop :=
  ∀ (q : ℕ) (η : ℝ), 2 ≤ q → 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ (k n T : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
      (1 + η) * (3 / (2 * (1 - 2 / ((q : ℝ) ^ 2 + 1))) * (n * Real.log n)) +
          C * n * (k * Real.log (2 * k) * (k + Real.log (1 / ε))) ≤ T →
        IsCoherentDesign (randomEdgeLaw q (unifW n) T) k ε

end StrongKDesign

end
