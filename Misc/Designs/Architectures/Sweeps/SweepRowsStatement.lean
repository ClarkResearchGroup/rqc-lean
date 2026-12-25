import StrongDesign.Brickwork.GridDStatement
import StrongKDesign.Rows.Statement
import StrongKDesign.SweepStatement
import Misc.Designs.StrongKDesign.Rows.Statement
import Misc.Designs.StrongKDesign.SweepStatement

/-!
# Strong `k`-designs from consecutive sweeps: architectures

Instances of `SweepDesignK` (`StrongKDesign/SweepStatement.lean`). This file imports only Mathlib (through the Statement
files it imports) and is part of the audit surface. The architecture enters only through its count for `k = 2`; the
additional `(k − 2) gsNmid` sweeps are `O(log n)` for every connected graph (`MiddleSweepLog`).

* `SweepAnyGraphK`: any connected graph, with the count `pathR₂` for `k = 2`, linear in `n`;
* `SweepExpanderK`: `C log n` sweeps of a connected graph with edge expansion `≥ h`;
* `SweepBrickworkK`: `D`-dimensional brickwork, with `78 D² L + 97 log (L^{2D}/ε') + 512` sweeps for `k = 2`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Any connected graph.** `sweepR (pathR₂ n q)` consecutive graph sweeps have strong `k`-error `≤ ε`. -/
def SweepAnyGraphK : Prop :=
  ∀ (n q k g : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < ε → ε ≤ 1 → G.Connected →
    HasWindows S 1 (Tiled R (GraphSweep G g)) → sweepR (pathR₂ n q) n q k g (pathGap q k) ε ≤ R →
    SErrLe (lawAvg (q := q) S) k ε

/-- **Expanders.** For fixed `q, k, g, h, ε`, `C log n` consecutive sweeps of a connected graph with edge expansion
`≥ h` have strong `k`-error `≤ ε`. The constant does not depend on `n` or on the graph; the degree is at most `g + 1`
because the graph has a `g`-sweep. -/
def SweepExpanderK : Prop :=
  ∀ (q k g : ℕ) (h ε : ℝ), 2 ≤ q → 1 ≤ g → 3 ≤ k → 0 < h → 0 < ε → ε ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R M : ℕ) (S : Fin M → Edge n),
      2 ≤ n → G.Connected → EdgeExpansionGe G h → HasWindows S 1 (Tiled R (GraphSweep G g)) →
      C * Real.log n ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- **Brickwork.** `D`-dimensional brickwork on `L^D` sites of `s` sweeps (periods of `2D` layers) has strong `k`-error
`≤ ε` for `s ≥ sweepR R₂` with `R₂ ε' = 78 D² L + 97 log (L^{2D}/ε') + 512`. -/
def SweepBrickworkK : Prop :=
  ∀ (L D q k s M : ℕ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
    sweepR (fun ε' => 78 * (D : ℝ) ^ 2 * L + 97 * Real.log ((L : ℝ) ^ (2 * D) / ε') + 512) (L ^ D) q k (4 * D - 2)
      (pathGap q k) ε ≤ s →
    SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
