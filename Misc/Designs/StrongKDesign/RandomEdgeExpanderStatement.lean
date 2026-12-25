import Misc.Designs.StrongKDesign.RandomEdge.ExpanderStatement
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Strong `k`-designs from random edges of an expander under `SleLarge` (Theorem RE): statements

Note: `Notes/wip/witness/random_edge_expander.md` (Theorem RE). This file imports only Mathlib (through the
Statement file `Misc/Designs/StrongKDesign/RandomEdgeExpanderStatement.lean`, which holds the model and the shared
constants, and those it imports). The proofs are in `Misc/Designs/StrongKDesign/RandomEdgeExpanderFree.lean`.

Theorem RE assumes the threshold `SleLarge` and uses the gate count
**`reDepth = (k − 1) reT2(ε_L) + (k − 2) reNstar`**, `ε_L = min (kEpsTwo 136 ε k) (sleEta … θ)`, `θ = kTheta 136 ε k`.
So `reDepth = O_{q,k,d,h,Δ}(n (log n + 2^{k−2} log (1/ε)))` once `SleLarge` holds. Numbers (`q = 2`, `k = 3`,
`d = 3`, `h = 1/2`, `Δ = 1`, `ε = 0.01`, `E = 3n/2`, `n = 10⁶`): `reDepth = 3.3·10³⁸`; at `h = 0.18`,
`reDepth = 9.2·10³⁸`. It is superseded by Theorem RE′ (`RandomEdgeExpanderKGapAll`, same order in `n` and `ε`,
every `n ≥ 2`, no `SleLarge`).

## Main statements

* `MiddleRandomEdgeGapS`: the middle theorem: after a seed of `a` gates with `(1,1)` error `≤ sleEta`, under
  `SleLarge`, `b ≥ reNstar` further random gates give `AFwdLe … k θ`.
* `RandomEdgeExpanderKGapS` (Theorem RE): under `SleLarge`, `T ≥ reDepth` random gates have strong `k`-error
  `≤ ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The gate count of Theorem RE**: `(k − 1) reT2(ε_L) + (k − 2) reNstar` at `θ = kTheta 136 ε k`, with
`ε_L = min (kEpsTwo 136 ε k) (sleEta … θ)`. -/
def reDepth (n q k d E : ℕ) (h Δ ε : ℝ) : ℕ :=
  (k - 1) * reT2 n q E h (min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k))) +
    (k - 2) * reNstar n q k d E h Δ (kTheta 136 ε k)

/-- **Middle theorem for random edges of an expander.** On a connected graph with max degree
`≤ d` and edge expansion `≥ h`, under `SleLarge`, after a seed of `a` random gates with `(1,1)` error `≤ sleEta`,
`b ≥ reNstar` further random gates bring every sector within the middle target `θ`. -/
def MiddleRandomEdgeGapS : Prop :=
  ∀ (n q k d : ℕ) (h θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℕ),
    2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < θ → θ ≤ 1 / 2 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) θ →
    ParErrLe (iidLawW n q (reW G) a) 1 1 (sleEta n q k d (pathGap q k) θ) →
    reNstar n q k d (reE G) h (pathGap q k) θ ≤ b → AFwdLe (iidLawW n q (reW G) (a + b)) k θ

/-- **Theorem RE (single log for random edges of an expander).** On a connected graph with max degree `≤ d` and
edge expansion `≥ h`, under `SleLarge`, `T ≥ reDepth` i.i.d. Haar gates on uniformly random ordered edges of the
graph have strong `k`-error `≤ ε`. -/
def RandomEdgeExpanderKGapS : Prop :=
  ∀ (n q k d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ),
    2 ≤ q → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) (kTheta 136 ε k) →
    reDepth n q k d (reE G) h (pathGap q k) ε ≤ T → SErrLe (iidLawW n q (reW G) T) k ε

end StrongKDesign

end
