import Architectures.RandomEdges.WindowArith
import StrongKDesign.RandomEdge.Window.TwoPart

/-!
# Two parts joined by few edges: the closed theorems

Proofs of the propositions of `Architectures/RandomEdges/WindowStatement.lean`. The only non-arithmetic assumption is
`0 < pathGap q k`.

## Main results

* `windowTwoPart`: the two-part theorem for a general edge weight `w` (`WinTwoPart q k`, defined in
  `StrongKDesign/RandomEdge/Window/Defs.lean`), for every `q ≥ 2` and `k ≥ 2`;
* `windowMatchedEx : WindowMatchedEx`: two cliques of `m` sites joined by `β ≥ 1` edges; if `T₂` gates have strong
  2-error at most `θ ≤ 1/4`, then every `T ≥ C exp (C β log m / m) · T₂` has strong `k`-error at most `θ`, with `C`
  depending on `q` and `k` only;
* `windowMatchedSparseEx : WindowMatchedSparseEx`: the case `β log m ≤ a m`, with the factor `C exp (C a)`.

## Proof

`win_twoPart` (`StrongKDesign/RandomEdge/Window/TwoPart.lean`) gives the two-part theorem. `WindowArith.lean` applies it
to the two cliques, bounds the number of gates through the cut between them, and passes from the forward error to the
strong error.
-/

namespace StrongKDesign

/-- **The two-part theorem**, for every edge weight, from `0 < pathGap q k`. -/
theorem windowTwoPart : ∀ q k : ℕ, 2 ≤ q → 2 ≤ k → 0 < pathGap q k → WinTwoPart q k :=
  fun _ _ hq hk hΔ => win_twoPart hq hk hΔ

/-- **Matched strong additive reduction for two cliques joined by `β ≥ 1` edges.** -/
theorem windowMatchedEx : WindowMatchedEx :=
  windowMatchedEx_of_twoPart fun q k hq hk hΔ => windowTwoPart q k hq (by omega) hΔ

/-- **Matched strong additive reduction for two cliques joined by few edges**, `β log m ≤ a m`. -/
theorem windowMatchedSparseEx : WindowMatchedSparseEx :=
  windowMatchedSparseEx_of_matched windowMatchedEx

end StrongKDesign
