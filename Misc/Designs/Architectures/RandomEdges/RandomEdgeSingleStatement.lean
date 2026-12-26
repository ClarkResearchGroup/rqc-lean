import Misc.Designs.StrongKDesign.RandomEdge.ExpanderStatement
import Misc.Designs.StrongKDesign.RandomEdge.SingleStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Strong `k`-designs from random edges of any connected graph, single-log middle: statements

This file imports only Mathlib (through the Statement files `Designs/Model/GraphWeightStatement.lean` and
`Misc/Designs/StrongKDesign/RandomEdge/SingleStatement.lean`) and is part of the audit surface. The proofs are in
`Misc/Designs/Architectures/RandomEdges/RandomEdgeSingleFree.lean`. Write-up: `Notes/13_12_single_log_middle_any_graph.tex`,
Section 9.

## The model

`G` is a connected graph on the `n` sites with `E = reE G` edges. Each of `T` gates is an independent Haar gate on
`U(q²)` acting on an ordered pair of adjacent sites drawn uniformly (`reW G`), all choices independent: the law
`iidLawW n q (reW G) T`, as in `Misc/Designs/Architectures/RandomEdges/RandomEdgeGraphStatement.lean`. There is no expansion or
degree condition. Errors are in the half norm (`SErrLe`). No path-gap hypothesis is needed (`pathGap_pos`).

## What is new

The middle count `reNarb = O(E log² n)` of `RandomEdgeGraphStatement.lean` has two factors `log n` in the `Q` sectors.
Here the `Q` sectors take `rsNQ = O(E log n)` gates (`Misc/Designs/StrongKDesign/RandomEdge/SingleStatement.lean`), on
systems with `rsL ≤ n`, where `rsL = O(log n)`. The dependence on the other parameters is
`rsNQ = O(E k² M² Δ⁻² log (n k/(θ Δ)))` with `M = rsM = O(log k + log (1/Δ))`; the constants are explicit and large,
so `rsNmid` below takes the smaller of the two counts.

## Constants

With `Δ` the lower bound on the path gap and `θ` the half-norm target of the middle:
* `RsLarge n q k Δ θ`: `rsL ≤ n` and `2 arbEll ≤ n`, the system sizes on which the single-log count applies;
* `rsN0 = max rsNQ ⌈(1 + reAord) arbLam⌉`: gates for the `Q` sectors and the ordinary sectors;
* `rsNstar = rsN0 + midJ k · lvlN (reAlvlArb) k θ`: the single-log middle count, with seed accuracy
  `rsEtaStar = min rsEta etaArbLvl`;
* `rsNmid`, `rsEtaMid`: the middle on every system size (`min rsNstar reNarb` under `RsLarge`, else `reNarb`);
* `rsSeedEta n q k Δ ε = min (kEpsTwo 136 ε k) (rsEtaMid …)` with `θ = kTheta 136 ε k`: accuracy of the `k = 2` seed;
* `rsDepthLift n q k E T₂ Δ ε = (k − 1) T₂ + (k − 2) rsNmid`.

## Main statements

* `RandomEdgeSingleMiddle`: under `RsLarge`, `b ≥ rsNstar` gates after a seed with `(1,1)` parallel error at most
  `rsEtaStar` give the forward middle bound `AFwdLe … k θ`.
* `RandomEdgeSingleMiddleAll`: the same on every system size with `rsNmid`, `rsEtaMid`.
* `RandomEdgeGraphKLiftSingle`: a `k = 2` seed with error `rsSeedEta` lifts to strong `k`-error `ε` after
  `rsDepthLift` gates.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The system is large enough for the single-log `Q`-sector bound and for the level step. -/
def RsLarge (n q k : ℕ) (Δ θ : ℝ) : Prop := rsL n q k Δ θ ≤ n ∧ 2 * arbEll n q k θ ≤ n

/-- Gates for the ordinary and `Q` sectors. -/
def rsN0 (n q k E : ℕ) (Δ θ : ℝ) : ℕ := max (rsNQ n q k E Δ θ) ⌈(1 + reAord q k E Δ) * arbLam n q k θ⌉₊

/-- The single-log middle count. -/
def rsNstar (n q k E : ℕ) (Δ θ : ℝ) : ℕ := rsN0 n q k E Δ θ + midJ k * lvlN (reAlvlArb n q k E Δ θ) k θ

/-- The seed accuracy of the single-log middle. -/
def rsEtaStar (n q k : ℕ) (Δ θ : ℝ) : ℝ := min (rsEta n q k Δ θ) (etaArbLvl n q k θ)

/-- Gates of the middle for every `n`: `min rsNstar reNarb` under `RsLarge`, else `reNarb`. -/
def rsNmid (n q k E : ℕ) (Δ θ : ℝ) : ℕ := by
  classical exact if RsLarge n q k Δ θ then min (rsNstar n q k E Δ θ) (reNarb n q k E Δ θ) else reNarb n q k E Δ θ

/-- Seed accuracy of the middle for every `n`. -/
def rsEtaMid (n q k : ℕ) (Δ θ : ℝ) : ℝ := by
  classical exact if RsLarge n q k Δ θ then min (rsEtaStar n q k Δ θ) (etaArbLvl n q k θ) else etaArbLvl n q k θ

/-- Seed accuracy of the lift. -/
def rsSeedEta (n q k : ℕ) (Δ ε : ℝ) : ℝ := min (kEpsTwo 136 ε k) (rsEtaMid n q k Δ (kTheta 136 ε k))

/-- Depth of the lift from a seed of `T₂` gates. -/
def rsDepthLift (n q k E T₂ : ℕ) (Δ ε : ℝ) : ℕ := (k - 1) * T₂ + (k - 2) * rsNmid n q k E Δ (kTheta 136 ε k)

/-- **Single-log middle theorem for random edges of any connected graph.** On a system with `RsLarge`, if the
first `a` uniformly random edges of `G` give `(1,1)` parallel error at most `rsEtaStar`, then after `b ≥ rsNstar`
further ones the forward middle bound `AFwdLe … k θ` holds. -/
def RandomEdgeSingleMiddle : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected →
    RsLarge n q k (pathGap q k) θ →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaStar n q k (pathGap q k) θ) →
    rsNstar n q k (reE G) (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Middle theorem for random edges of any connected graph, every system size.** If the first `a` uniformly
random edges of `G` give `(1,1)` parallel error at most `rsEtaMid`, then after `b ≥ rsNmid` further ones the
forward middle bound `AFwdLe … k θ` holds. -/
def RandomEdgeSingleMiddleAll : Prop :=
  ∀ (n q k : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ n → 2 ≤ q → 2 ≤ k → 0 < θ → θ ≤ 1 / 2 → G.Connected →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (rsEtaMid n q k (pathGap q k) θ) →
    rsNmid n q k (reE G) (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Lifting a `k = 2` seed on any connected graph with the single-log middle.** If every `m ≥ T₂` uniformly
random edges of `G` give strong 2-error at most `rsSeedEta` and `T₂` of them give `(1,1)` parallel error at most
`rsSeedEta`, then `T ≥ rsDepthLift` of them give strong `k`-error at most `ε`. -/
def RandomEdgeGraphKLiftSingle : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
    2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected →
    (∀ m, T₂ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (rsSeedEta n q k (pathGap q k) ε)) →
    ParErrLe (iidLawW n q (reW G) T₂) 1 1 (rsSeedEta n q k (pathGap q k) ε) →
    rsDepthLift n q k (reE G) T₂ (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
