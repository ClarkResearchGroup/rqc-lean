import Designs.Model.TwoQueries.Statement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# A fixed circuit with the smallest number of gates for strong additive error, `k = 2` (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`).

* `StrongDesignFewGates`: on `n = 2^D` sites there is a fixed schedule of `(1 + η) n log n / (4 log ((q² + 1)/2))` gates that
  is a strong 2-design, for every fixed error. For qubits this is `0.55 log n` gates per site. By `GateCountLower`
  (`Results/LowerBounds/GateCount`) even a weak additive design needs as many, to leading order.

An operator spreads inside a set of `o(n)` sites, the hub, while the other sites wait; then layers of a hypercube act on all
sites. The number of layers is larger than the smallest possible one (`StrongDepthLowerSharp`,
`Results/LowerBounds/EveryCircuit`); the statement does not bound it.
-/

noncomputable section

namespace StrongDesign

open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Strong 2-designs with as few gates as weak ones.** For `η, ε > 0` and all large `D` there is a fixed schedule of at most
`(1 + η) n log n / (4 log ((q² + 1)/2))` gates on `n = 2^D` sites that is a strong 2-design with additive error `ε`. -/
def StrongDesignFewGates : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∃ (L : ℕ) (S : Fin L → Edge (2 ^ D)),
      (L : ℝ) ≤ (1 + η) * ((2 : ℝ) ^ D * Real.log ((2 : ℝ) ^ D) / (4 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ∧
      IsStrongDesign (circuitLaw q S) 2 ε

end StrongDesign

end
