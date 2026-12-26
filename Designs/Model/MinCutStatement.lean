import Designs.Constants.AnyGraphStatement
import Designs.Model.RandomEdgeStatement

/-!
# Random edges of a `c`-edge-connected graph: constants

This file imports only Mathlib (through other Statement files) and is part of the audit surface. It holds two
constants of the theorems for gates on uniformly random edges of a connected graph `G` with `E` edges on `n` sites
that is `c`-edge-connected (`SimpleGraph.IsEdgeConnected G c`: removing fewer than `c` edges leaves it connected). The
counts of the first middle theorem are in `Misc/Designs/StrongKDesign/RandomEdge/CutStatement.lean`. Write-up:
`Notes/14_12_tree_packing_lift.tex`.

## Constants

* `rcSigma c = max 1 (c/2)`: the value of a fractional packing of spanning trees of `G` in which every edge has
  probability at most `1/rcSigma c`. A `c`-edge-connected graph has one of value `c/2` (weighted
  Nash-Williams–Tutte, `Designs/Graphs/TreePacking.lean`), and every connected graph one of value `1`.
* `rcAord q k E c Δ = randTreeC q k Δ · E / rcSigma c`: the per-gate rate of the ordinary sectors. It is `reAord`
  (`Misc/Designs/StrongKDesign/RandomEdge/ExpanderStatement.lean`) with `E` replaced by `E / rcSigma c`.
-/

noncomputable section

namespace StrongKDesign

/-- The packing value used for a `c`-edge-connected graph: `max 1 (c/2)`. -/
def rcSigma (c : ℕ) : ℝ := max 1 ((c : ℝ) / 2)

/-- Per-gate rate of the ordinary sectors on a `c`-edge-connected graph: `randTreeC · E / rcSigma c`. -/
def rcAord (q k E c : ℕ) (Δ : ℝ) : ℝ := randTreeC q k Δ * ((E : ℝ) / rcSigma c)

end StrongKDesign

end
