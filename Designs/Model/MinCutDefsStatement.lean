import Designs.Graphs.ExpansionStatement
import Designs.Model.GraphWeightStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.ConstantsStatement
import Designs.Model.RandomEdgeStatement

/-!
# Matched strong additive reduction from `k` to `2` for random edges: the model

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

`G` is a connected graph on `n` sites with `E = reE G` edges and edge connectivity `c` (`IsMinCut G c`), and each of
`T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of adjacent sites drawn uniformly
(`iidLawW n q (reW G) T`).

## Main definition

* `IsMinCut G c`: the smallest cut of `G` has `c` edges.

The theorems are stated in `Designs/Strong/Additive/HigherMoments/RandomEdges/Statement.lean`,
`Designs/Strong/Additive/HigherMoments/RandomEdges/ErrorOverNStatement.lean` and
`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Statement.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `c` is the edge connectivity of `G`: removing fewer than `c` edges leaves `G` connected, and some nonempty
proper set `A` of sites has exactly `c` edges leaving it. -/
def IsMinCut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : ℕ) : Prop :=
  G.IsEdgeConnected c ∧ ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = c

end StrongKDesign

end
