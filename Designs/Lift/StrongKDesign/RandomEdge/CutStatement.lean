import StrongKDesign.RandomEdge.SingleStatement
import StrongKDesign.RandomEdge.WeakStatement

/-!
# Random edges of a `c`-edge-connected graph: constants

This file imports only Mathlib (through the Statement files `StrongKDesign/RandomEdge/ExpanderStatement.lean` and
`StrongKDesign/RandomEdge/SingleStatement.lean`) and is part of the audit surface. It holds the constants of the
middle theorem for gates on uniformly random edges of a connected graph `G` with `E` edges on `n` sites that is
`c`-edge-connected (`SimpleGraph.IsEdgeConnected G c`: removing fewer than `c` edges leaves it connected). The
headline statements that use them are in `Misc/Designs/Architectures/RandomEdges/RandomEdgeCutStatement.lean`. Write-up:
`Notes/14_12_tree_packing_lift.tex`.

## Constants

* `rcSigma c = max 1 (c/2)`: the value of a fractional packing of spanning trees of `G` in which every edge has
  probability at most `1/rcSigma c`. A `c`-edge-connected graph has one of value `c/2` (weighted
  Nash-Williams–Tutte, `RandomEdge/TreePacking.lean`), and every connected graph one of value `1`.
* `rcNQ n q k E c Δ θ = ⌈2 (E / rcSigma c) rsMuInv log (2 rsZ0 / midTmin k θ)⌉₊`: gates for the `Q` sectors. It is
  `rsNQ` (`StrongKDesign/RandomEdge/SingleStatement.lean`) with the number of edges `E` replaced by
  `E / rcSigma c`, of order `(E/c) k² rsM² Δ⁻² log (n k/(θ Δ))`.
* `rcAord q k E c Δ = randTreeC q k Δ · E / rcSigma c`: the per-gate rate of the ordinary sectors. It is `reAord`
  (`Misc/Designs/StrongKDesign/RandomEdge/ExpanderStatement.lean`) with `E` replaced by `E / rcSigma c`.
-/

noncomputable section

namespace StrongKDesign

/-- The packing value used for a `c`-edge-connected graph: `max 1 (c/2)`. -/
def rcSigma (c : ℕ) : ℝ := max 1 ((c : ℝ) / 2)

/-- Gates for the `Q` sectors on a `c`-edge-connected graph with `E` edges:
`⌈2 (E / rcSigma c) rsMuInv log (2 rsZ0 / midTmin k θ)⌉₊`. -/
def rcNQ (n q k E c : ℕ) (Δ θ : ℝ) : ℕ :=
  ⌈2 * ((E : ℝ) / rcSigma c) * rsMuInv q k Δ * Real.log (2 * rsZ0 n q k Δ / midTmin k θ)⌉₊

/-- Per-gate rate of the ordinary sectors on a `c`-edge-connected graph: `randTreeC · E / rcSigma c`. -/
def rcAord (q k E c : ℕ) (Δ : ℝ) : ℝ := randTreeC q k Δ * ((E : ℝ) / rcSigma c)

end StrongKDesign

end
