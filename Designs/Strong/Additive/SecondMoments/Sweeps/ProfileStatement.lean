import Designs.Graphs.ExpansionStatement
import Designs.Model.SweepStatement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.WindowsStatement
import Results.Constants

/-!
# Two copies on any connected graph: edge boundaries

Sweeps of a connected graph `G` of maximum degree `Δ` give a strong 2-design after
`O(Δ · boundarySum G + log (n/ε))` of them, where `boundarySum G` is read off from the edge boundaries of `G`. This
file imports only Mathlib (through the Statement and Defs files it imports) and is part of the audit surface.

## Definitions, in `Results/Constants.lean`

* `boundarySum G = ∑_{1 ≤ s ≤ n/2} 1 / edgeProfile G s`. It is meaningful for connected `G`, where
  `edgeProfile G s ≥ 1` on this range.

## Statements

A window is a gate list that fires every edge of `G` (`CoversG G`); it may contain other gates, and there may be
arbitrary gates between windows. The local dimension is any `q ≥ 2`.

* `BoundarySumHalf`: `boundarySum G ≤ n/2` on every connected graph.
* `BoundarySumLog`: edge expansion `≥ h` gives `boundarySum G ≤ (1 + log n) / h`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- `boundarySum G ≤ n/2`. -/
def BoundarySumHalf : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → boundarySum G ≤ n / 2

/-- Edge expansion makes `boundarySum G` logarithmic. -/
def BoundarySumLog : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ), 0 < h → EdgeExpansionGe G h →
    boundarySum G ≤ (1 + Real.log n) / h

end StrongKDesign

end
