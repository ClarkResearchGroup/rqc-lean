import StrongDesign.ExpanderDefs
import StrongKDesign.RandomEdge.ExpanderStatement
import StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Strong `k`-designs from random edges of a graph: definitions for the gate counts

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

`G` is a graph on `n` sites with `E = reE G` edges. Each of `T` gates is an independent Haar gate on `U(q²)` acting on
an ordered pair of adjacent sites drawn uniformly (`ApproxDesign.randomEdgeLaw q (reW G) T`). Edge expansion at least `h`
(`EdgeExpansionGe G h`) means that every set `A` of at most `n/2` sites has at least `h |A|` edges leaving it. The
conclusions are strong approximate designs (`ApproxDesign.IsStrongDesign`).

## Main definitions

* `starGraph c`: the star with centre `c`.
* `exSeedC q`: the factor of the strong 2-design count.

The gate counts are stated in `Architectures/RandomEdges/DepthCascStatement.lean`. The versions with existential
constants are in `Misc/Designs/Architectures/RandomEdges/DepthStatement.lean`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The star on `n` sites with centre `c`: `c` is adjacent to every other site, and there are no other edges. -/
def starGraph {n : ℕ} (c : Fin n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun i _ => i = c

instance starGraph_decAdj {n : ℕ} (c : Fin n) : DecidableRel (starGraph c).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (i = c ∨ j = c)))

/-! ## Explicit constants -/

/-- The factor of the strong 2-design count: accuracy `η` takes at most `exSeedC q · (E/h) (log n + 1 + log (1/η))`
gates. It is the same for every local dimension. -/
def exSeedC (_q : ℕ) : ℝ := 34

end StrongKDesign

end
