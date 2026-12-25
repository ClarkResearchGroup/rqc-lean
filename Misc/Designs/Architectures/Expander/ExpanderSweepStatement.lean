import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.Architectures.Expander.ExpanderSingleLogStatement

/-!
# Strong `k`-designs from a repeated sweep of a bounded-degree expander: statement

This file imports only Mathlib (through the Statement files of `Architectures/Expander/`). The proof is in
`Misc/Designs/Architectures/Expander/ExpanderSweepFree.lean`. `SweepExpanderK`
(`Misc/Designs/Architectures/Sweeps/SweepRowsStatement.lean`) is asymptotically better: `C log n` repetitions at every
`n ≥ 2`, for every order of the gates in the sweep.

A graph `G` of maximum degree `≤ D` has one fixed sweep of at most `2D − 1` matching layers (a layer is a list of edges
of `G`, no two sharing a site). Repeating it `R ≥ sleRmid` times is a strong `k`-design, for every `q`, `k` and `ε`; the
depth is at most `(2D − 1) R`. The constant `sleRmid` (`ExpanderSingleLogStatement.lean`) is linear in `log n` once `n`
exceeds the threshold `SleLarge`, which depends on `ε`. No path-gap hypothesis is needed (`pathGap_pos`); unlike in
`ExpanderKDesignLogGap`, Win's spanning-tree criterion is not assumed.

## Main statement

* `ExpanderKSweepGap`.
-/

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from a repeated sweep of an expander.** A connected graph with maximum degree `≤ D` and edge
expansion `≥ h > 0` has a list of at most `2D − 1` matching layers whose `R`-fold repetition has strong `k`-error `≤ ε`
whenever `R ≥ sleRmid`. The list does not depend on `q`, `k`, `ε` or `R`. -/
def ExpanderKSweepGap : Prop :=
  ∀ (n D : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ n → 2 ≤ D → 0 < h → G.Connected → MaxDegLe G D → EdgeExpansionGe G h →
    ∃ layers : List (List (Edge n)), layers.length ≤ 2 * D - 1 ∧ (∀ l ∈ layers, IsMatchingLayer G l) ∧
      ∀ (q k R : ℕ) (ε : ℝ), 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
        sleRmid n q k (2 * D - 2) D h (pathGap q k) ε ≤ R →
        SErrLe (lawAvg (q := q) ((List.replicate R layers.flatten).flatten).get) k ε

end StrongKDesign
