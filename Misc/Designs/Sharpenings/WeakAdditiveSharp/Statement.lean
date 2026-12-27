import Designs.Model.AllToAllStatement
import Designs.Model.MatchingStatement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.Definitions.DesignVariants
import Results.Definitions.ScheduleLaw

/-!
# Weak additive error, `k = 2`: the sharp leading terms (statements)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`). `n → ∞` with `q` and `ε` fixed.

* `WeakDesignMatchingsSharp`: random perfect matchings, `log n / (2 log ((q² + 1)/2))` layers (qubits `0.55 log n`). By
  `GateCountLower` (`Results/LowerBounds/GateCount`) no circuit does better, in gates or in layers.
* `WeakDesignPairsSharp`: uniformly random pairs of sites, `(q² + 1)/(4 (q² - 1)) n log n` gates (qubits `0.83 log n` gates
  per site). By `RandomEdgeAdditiveLowerSharp` (`Results/LowerBounds/EveryCircuit`) no other probabilities of the pairs do
  better. At this gate count some sites have no gate.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open ApproxDesign (IsWeakDesign scheduleLaw)

/-- **Random perfect matchings, weak additive error.** For `η, ε > 0` and all large even `n`,
`T ≥ (1 + η) log n / (2 log ((q² + 1)/2))` independent uniformly random perfect matchings form a weak 2-design with additive
error `ε`. -/
def WeakDesignMatchingsSharp : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → Even n →
    (1 + η) * (Real.log n / (2 * Real.log (((q : ℝ) ^ 2 + 1) / 2))) ≤ T →
      IsWeakDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

/-- **Uniformly random pairs of sites, weak additive error.** For `η, ε > 0` and all large `n`,
`T ≥ (1 + η) (q² + 1)/(4 (q² - 1)) n log n` independent gates on uniformly random pairs form a weak 2-design with additive
error `ε`. -/
def WeakDesignPairsSharp : Prop :=
  ∀ (q : ℕ) (η ε : ℝ), 2 ≤ q → 0 < η → 0 < ε → ∃ n₀ : ℕ, ∀ (n T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    n₀ ≤ n → (1 + η) * (((q : ℝ) ^ 2 + 1) / (4 * ((q : ℝ) ^ 2 - 1)) * n * Real.log n) ≤ T →
      IsWeakDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) 2 ε

end StrongDesign

end
