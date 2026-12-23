import StrongKDesign.RandomEdge.CutStatement
import Architectures.RandomEdges.RandomEdgeSingleStatement

/-!
# Strong `k`-designs from random edges of a `c`-edge-connected graph: statements

This file imports only Mathlib (through the Statement files `StrongKDesign/RandomEdge/CutStatement.lean` and
`Architectures/RandomEdges/RandomEdgeSingleStatement.lean` and those they import) and is part of the audit surface.
The proofs are in `Architectures/RandomEdges/RandomEdgeCutFree.lean`. Write-up: `Notes/14_12_tree_packing_lift.tex`.

## The model

As in `Architectures/RandomEdges/RandomEdgeSingleStatement.lean`: `G` is a connected graph on the `n` sites with
`E = reE G` edges, and each of `T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of adjacent
sites drawn uniformly (`reW G`), all choices independent (`iidLawW n q (reW G) T`). In addition `G` is
`c`-edge-connected (`G.IsEdgeConnected c`, Mathlib): removing fewer than `c` edges leaves it connected. Every
connected graph is `1`-edge-connected. Errors are in the half norm (`SErrLe`). The only non-arithmetic assumption is
`0 < pathGap q k`.

## What is new

The single-log middle count `rsNstar` of `RandomEdgeSingleStatement.lean` spends `O(E log n)` gates on the `Q`
sectors and on the ordinary sectors. Here these two parts take `O((E / c) log n)` gates: `E` is replaced by
`E / rcSigma c` with `rcSigma c = max 1 (c/2)` (`StrongKDesign/RandomEdge/CutStatement.lean`). The proof averages
the blocks of the single-log argument over a fractional packing of spanning trees in which every edge has
probability at most `1/rcSigma c`, and runs the count of the `Q` sectors on the time scale `E / rcSigma c`, which
is possible because every set of sites that the count follows has at least `c` crossing edges. The pair-removal
levels are those of `rsNstar`, unchanged. For `c ≤ 2` the counts coincide with `rsNstar`.

## Constants

With `Δ` the lower bound on the path gap and `θ` the half-norm target of the middle:
* `rcN0 = max rcNQ ⌈(1 + rcAord) arbLam⌉`: gates for the `Q` sectors and the ordinary sectors;
* `rcNstar = rcN0 + midJ k · lvlN (reAlvlArb) k θ`: the middle count on large systems (`RsLarge`), with seed
  accuracy `rsEtaStar`;
* `rcNmid`: the middle count on every system size (`min rcNstar reNarb` under `RsLarge`, else `reNarb`), with seed
  accuracy `rsEtaMid`;
* `rcDepthLift n q k E c T₂ Δ ε = (k − 1) T₂ + (k − 2) rcNmid`, with seed accuracy `rsSeedEta`.

## Main statements

* `RandomEdgeCutMiddle`: under `RsLarge`, `b ≥ rcNstar` gates after a seed with `(1,1)` parallel error at most
  `rsEtaStar` give the forward middle bound `AFwdLe … k θ`.
* `RandomEdgeCutMiddleAll`: the same on every system size with `rcNmid`, `rsEtaMid`.
* `RandomEdgeGraphKLiftCut`: a `k = 2` seed with error `rsSeedEta` lifts to strong `k`-error `ε` after
  `rcDepthLift` gates.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Gates for the ordinary and `Q` sectors on a `c`-edge-connected graph. -/
def rcN0 (n q k E c : ℕ) (Δ θ : ℝ) : ℕ :=
  max (rcNQ n q k E c Δ θ) ⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊

/-- The middle count on a `c`-edge-connected graph. -/
def rcNstar (n q k E c : ℕ) (Δ θ : ℝ) : ℕ := rcN0 n q k E c Δ θ + midJ k * lvlN (reAlvlArb n q k E Δ θ) k θ

/-- Gates of the middle for every `n`: `min rcNstar reNarb` under `RsLarge`, else `reNarb`. -/
def rcNmid (n q k E c : ℕ) (Δ θ : ℝ) : ℕ := by
  classical
  exact if RsLarge n q k Δ θ then min (rcNstar n q k E c Δ θ) (reNarb n q k E Δ θ) else reNarb n q k E Δ θ

/-- Depth of the lift from a seed of `T₂` gates on a `c`-edge-connected graph. -/
def rcDepthLift (n q k E c T₂ : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * T₂ + (k - 2) * rcNmid n q k E c Δ (kTheta 136 ε k)

/-- **Middle theorem for random edges of a `c`-edge-connected graph.** On a system with `RsLarge`, if the first `a`
uniformly random edges of `G` give `(1,1)` parallel error at most `rsEtaStar`, then after `b ≥ rcNstar` further ones
the forward middle bound `AFwdLe … k θ` holds. -/
def RandomEdgeCutMiddle : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → 0 < pathGap q k → G.Connected → G.IsEdgeConnected c →
    RsLarge n q k (pathGap q k) θ →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaStar n q k (pathGap q k) θ) →
    rcNstar n q k (reE G) c (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Middle theorem for random edges of a `c`-edge-connected graph, every system size.** If the first `a`
uniformly random edges of `G` give `(1,1)` parallel error at most `rsEtaMid`, then after `b ≥ rcNmid` further ones
the forward middle bound `AFwdLe … k θ` holds. -/
def RandomEdgeCutMiddleAll : Prop :=
  ∀ (n q k c : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → 0 < pathGap q k → G.Connected → G.IsEdgeConnected c →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaMid n q k (pathGap q k) θ) →
    rcNmid n q k (reE G) c (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Lifting a `k = 2` seed on a `c`-edge-connected graph.** If every `m ≥ T₂` uniformly random edges of `G` give
strong 2-error at most `rsSeedEta` and `T₂` of them give `(1,1)` parallel error at most `rsSeedEta`, then
`T ≥ rcDepthLift` of them give strong `k`-error at most `ε`. -/
def RandomEdgeGraphKLiftCut : Prop :=
  ∀ (n q k c : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k → G.Connected → G.IsEdgeConnected c →
    (∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rsSeedEta n q k (pathGap q k) ε)) →
    ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rsSeedEta n q k (pathGap q k) ε) →
    rcDepthLift n q k (reE G) c T₂ (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
