import Designs.ApproxDesign.LawStatement
import Designs.Model.ErrorStatement
import Designs.Model.TwoQueries.LightConeStatement

/-!
# Strong `k`-designs from a designed schedule on any bounded-degree graph: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n ≥ 2` sites with maximum degree at most `Δ`. The schedule `S` is fixed before the gates are
drawn and may depend on `q`, `G`, `k` and `ε`; its gates are edges of `G`, grouped into `R` layers of disjoint gates
(`IsLayered`), with independent Haar gates on `U(q²)`. The conclusion is `ApproxDesign.IsStrongDesign (circuitLaw q S) k ε`
(`Designs/ApproxDesign/Statement.lean`): with `k` adaptive queries to any of `U, Uᵀ, U†, Ū` the circuit is told apart
from a Haar random unitary with probability at most `1/2 + ε/2`.

## Statements

* `ChosenDesign`: for all `q ≥ 2` and `Δ` there is `C` such that for all `k ≥ 2`, `n ≥ 2`, `G` and `0 < ε ≤ 1`
  there is such a schedule with `R ≤ C (diam G + k log (2 n k / ε))`. The constant does not depend
  on `k`, `n`, `ε` or the graph.

There is no relation between `Δ` and `q`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Strong `k`-designs from a designed schedule** on any connected graph of bounded degree, in depth
`O (diam G + k log (n k / ε))`. The constant is chosen after `q, Δ` and before `k, n, G, ε`. -/
def ChosenDesign : Prop :=
  ∀ (q Δ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          IsStrongDesign (circuitLaw q S) k ε

end Chosen

end StrongKDesign

end
