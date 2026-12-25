import StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.Graph.ExpanderSingleLogStatement
import Misc.Designs.StrongKDesign.Rows.Statement
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Middle.PathGap

/-!
# Single-log strong `k`-designs on bounded-degree expanders for graph-window schedules: statements

Notes: `Notes/wip/witness/single_log_expander.md` (with its referee report and `errata.md`), `mixed_constant.md`
(Theorem M and its lemmas) and `expander_theorem.md` (Theorem B); the Lean form of the argument is section 2 of
`Notes/wip/witness/expander_blueprint.md`. Graph windows `GraphWin` are defined in
`Designs/Lift/StrongKDesign/Graph/ExpanderSingleLogStatement.lean`, the `sle*` constants in
`Misc/Designs/StrongKDesign/Graph/ExpanderSingleLogStatement.lean`. The proofs are in
`Misc/Designs/Architectures/Expander/ExpanderSingleLogFree.lean`.

A schedule is counted in disjoint consecutive graph windows (`HasWindows`), extra gates allowed before, between and
after them. Every gate is an independent Haar gate on `U(q²)`; errors are in the half norm (`SErrLe`). No path-gap
hypothesis is needed (`pathGap_pos`).

## Constants

* `sleRstar n q k g d h Δ ε = (k − 1)(expanderR₂ n q (h/(2(2d − 1))) ε_L + 1) + (k − 2) sleNstar`
  (`θ = kTheta 136 ε k`, `ε_L = min (kEpsTwo 136 ε k) (sleEta … θ)`);
* `sleRmid`: the same with `sleNmid = if SleLarge then min sleNstar NarbR else NarbR` and the matching accuracy
  `sleEtaMid`, for every `n`.

So `R★ = O_{q,k,d,h,Δ}(g² (log n + 2^{k−2} log (1/ε)))` once `SleLarge` holds.

## Main statements

* `MiddleGraphGapS`: the middle theorem for graph windows of a connected graph with max degree `≤ d` and edge
  expansion `≥ h`, in the `MiddleWinAt` form, with `sleNstar` windows and seed accuracy `sleEta`, under `SleLarge`.
* `ExpanderGraphKGapS` (Theorem 1): under `SleLarge`, every schedule with `R ≥ sleRstar` disjoint consecutive graph
  windows has strong `k`-error `≤ ε`.
* `ExpanderGraphKGapAll` (Theorem 1′): for every `n ≥ 2`, the same with `R ≥ sleRmid`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Graph windows of Theorem 1: `(k − 1)(expanderR₂ ε_L + 1) + (k − 2) sleNstar`, at `θ = kTheta 136 ε k`. -/
def sleRstar (n q k g d : ℕ) (h Δ ε : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (expanderR₂ n q (sleWallH d h)
      (min (kEpsTwo 136 ε k) (sleEta n q k d Δ (kTheta 136 ε k))) + 1) +
    ((k : ℝ) - 2) * sleNstar n q k g d h Δ (kTheta 136 ε k)

/-- Graph windows of Theorem 1′: as `sleRstar` with `sleNmid` and `sleEtaMid`. -/
def sleRmid (n q k g d : ℕ) (h Δ ε : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (expanderR₂ n q (sleWallH d h)
      (min (kEpsTwo 136 ε k) (sleEtaMid n q k d Δ (kTheta 136 ε k))) + 1) +
    ((k : ℝ) - 2) * sleNmid n q k g d h Δ (kTheta 136 ε k)

/-- **Middle theorem for graph windows on an expander.** On a connected graph with max degree
`≤ d` and edge expansion `≥ h`, under `SleLarge`, `sleNstar` graph windows bring every sector within the middle
target, with seed accuracy `sleEta`. -/
def MiddleGraphGapS : Prop :=
  ∀ (n q k g d : ℕ) (h θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ q → 1 ≤ g → 3 ≤ k → 1 ≤ d → 0 < h → 0 < θ → θ ≤ 1 / 2 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) θ →
    MiddleWinAt n q k (GraphWin G g) θ (sleNstar n q k g d h (pathGap q k) θ) (sleEta n q k d (pathGap q k) θ)

/-- **Theorem 1 (single log on expanders).** On a connected graph with max degree `≤ d` and edge expansion `≥ h`,
under `SleLarge`, every schedule with `R ≥ sleRstar` disjoint consecutive graph windows has strong `k`-error
`≤ ε`. -/
def ExpanderGraphKGapS : Prop :=
  ∀ (n q k g d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ q → 1 ≤ g → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h → SleLarge n q k d (pathGap q k) (kTheta 136 ε k) →
    HasWindows S R (GraphWin G g) → sleRstar n q k g d h (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Theorem 1′ (every `n ≥ 2`).** As Theorem 1 without `SleLarge`, with `R ≥ sleRmid`. -/
def ExpanderGraphKGapAll : Prop :=
  ∀ (n q k g d : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 1 ≤ d → 0 < h → 0 < ε → ε ≤ 1 →
    G.Connected → MaxDegLe G d → EdgeExpansionGe G h →
    HasWindows S R (GraphWin G g) → sleRmid n q k g d h (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
