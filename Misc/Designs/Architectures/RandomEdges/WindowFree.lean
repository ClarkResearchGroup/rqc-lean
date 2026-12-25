import Misc.Designs.Architectures.RandomEdges.WindowArith
import Misc.Designs.StrongKDesign.RandomEdge.Window.TwoPart
import Misc.Designs.StrongKDesign.Middle.PathGapPos

/-!
# Two parts joined by few edges: the closed theorems

Proofs of the propositions of `Misc/Designs/Architectures/RandomEdges/WindowStatement.lean`. No path-gap hypothesis
is needed (`pathGap_pos`).

## Main results

* `windowTwoPart`: the two-part theorem for a general edge weight `w` (`WinTwoPart q k`, defined in
  `Misc/Designs/StrongKDesign/RandomEdge/Window/TwoPart.lean`), for every `q ≥ 2` and `k ≥ 2`;
* `windowMatchedEx : WindowMatchedEx`: two cliques of `m` sites joined by `β ≥ 1` edges; if `T₂` gates have strong
  2-error at most `θ ≤ 1/4`, then every `T ≥ C exp (C β log m / m) · T₂` has strong `k`-error at most `θ`, with `C`
  depending on `q` and `k` only;
* `windowMatchedSparseEx : WindowMatchedSparseEx`: the case `β log m ≤ a m`, with the factor `C exp (C a)`.

## Proof

`win_twoPart` (`Misc/Designs/StrongKDesign/RandomEdge/Window/TwoPart.lean`) gives the two-part theorem.
`WindowArith.lean` applies it to the two cliques, bounds the number of gates through the cut between them, and passes
from the forward error to the
strong error.
-/

namespace StrongKDesign

/-- **The two-part theorem**, for every edge weight. -/
theorem windowTwoPart : ∀ q k : ℕ, 2 ≤ q → 2 ≤ k → WinTwoPart q k :=
  fun _ _ hq hk => win_twoPart hq hk (pathGap_pos hq (by omega))

/-- **Matched strong additive reduction for two cliques joined by `β ≥ 1` edges.** -/
theorem windowMatchedEx : WindowMatchedEx :=
  windowMatchedEx_of_twoPart fun q k hq hk => windowTwoPart q k hq (by omega)

/-- **Matched strong additive reduction for two cliques joined by few edges**, `β log m ≤ a m`. -/
theorem windowMatchedSparseEx : WindowMatchedSparseEx :=
  windowMatchedSparseEx_of_matched windowMatchedEx

end StrongKDesign
