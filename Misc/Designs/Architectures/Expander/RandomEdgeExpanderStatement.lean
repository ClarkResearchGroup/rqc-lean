import Misc.Designs.StrongKDesign.RandomEdge.ExpanderStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Single-log strong `k`-designs from random edges of a bounded-degree expander: statement

Note: `Notes/wip/witness/random_edge_expander.md` (Theorem RE′); the Lean form of the argument is section 2 of
`Notes/wip/witness/random_edge_blueprint.md`. This file imports only Mathlib (through the Statement file
`Misc/Designs/StrongKDesign/RandomEdgeExpanderStatement.lean`, which defines the model `reW G` and the `re*` constants,
and those
it imports) and is part of the audit surface. The proof is in `Misc/Designs/Architectures/RandomEdges/RandomEdgeExpanderFree.lean`.

`G` is a connected graph on the `n` sites with max degree `≤ d` (`MaxDegLe`) and edge expansion `≥ h`
(`EdgeExpansionGe`) and `E = reE G` edges. Each of `T` gates is an independent Haar gate on `U(q²)` acting on an
ordered pair of adjacent sites drawn uniformly (`reW G`): the law `iidLawW n q (reW G) T`. Errors are in the half norm
(`SErrLe`). Besides the conditions on `G` there is no non-arithmetic assumption; in particular no
path-gap hypothesis is needed (`pathGap_pos`).

## Constants

**`reDepthAll = (k − 1) reT2(min (kEpsTwo 136 ε k) reEtaMid) + (k − 2) reNmid`** at `θ = kTheta 136 ε k`.

Under the threshold `SleLarge` (the one of `ExpanderGraphKGapS`; it does not involve `h`) the middle count is at
most `reNstar = O(n log n)`. Numbers (`q = 2`, `k = 3`, `d = 3`, `h = 1/2`, `Δ = 1`, `ε = 0.01`, `E = 3n/2`):
`SleLarge` from `n = 235 960`; at `n = 10⁶`, `sleCM = 1.63·10³¹`, `reAlvl = 1.38·10⁷`, `lvlN reAlvl = 1.65·10⁸`,
`reT2 = 2.33·10¹⁰`, `reNarb = 3.0·10¹⁴`, `reDepthAll = 3.0·10¹⁴`. The value `h = 1/2` is for illustration only:
large graphs of maximum degree 3 have edge expansion at most about `1/3`, random cubic graphs about `0.18`; at
`h = 0.18`, `sleCM = 4.5·10³¹`, `reT2 = 6.5·10¹⁰`, with `reNarb` and `reDepthAll` unchanged. The single-log count is
a scaling statement.

## Main statements

* `RandomEdgeExpanderKGapAll` (Theorem RE′): for every `n ≥ 2`, `T ≥ reDepthAll` random gates have strong
  `k`-error `≤ ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The gate count of Theorem RE′**: `(k − 1) reT2(ε_L) + (k − 2) reNmid` at `θ = kTheta 136 ε k`, with
`ε_L = min (kEpsTwo 136 ε k) (reEtaMid … θ)`. -/
def reDepthAll (n q k d E : ℕ) (h Δ ε : ℝ) : ℕ :=
  (k - 1) * reT2 n q E h (min (kEpsTwo 136 ε k) (reEtaMid n q k d Δ (kTheta 136 ε k))) +
    (k - 2) * reNmid n q k d E h Δ (kTheta 136 ε k)

/-- **Theorem RE′ (every `n ≥ 2`).** On a connected graph with max degree `≤ d` and edge expansion `≥ h`,
`T ≥ reDepthAll` i.i.d. Haar gates on uniformly random ordered edges of the graph have strong `k`-error `≤ ε`. -/
def RandomEdgeExpanderKGapAll : Prop :=
  ∀ (n q k d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h →
    reDepthAll n q k d (reE G) h (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
