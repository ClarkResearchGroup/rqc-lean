import Designs.Strong.Additive.SecondMoments.ArchitecturesStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement
import Designs.Graphs.GridDStatement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.AllToAllStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.ConstantsStatement
import Designs.Model.RandomEdgeStatement

/-!
# Strong 2-designs, architecture by architecture: statements of the special cases

The part of `Designs/Strong/Additive/SecondMoments/ArchitecturesStatement.lean` that the main line does not use. The
model and the notation are those of that file. `TwoDesignTypicalAllToAll`, `TwoDesignExpanderSweeps` and
`TwoDesignBrickworkLine` bound the advantage of every two-query experiment, and `TwoDesignGridRandomSites` the strong
2-error `SErrLe _ 2 ε`; the two are equivalent
(`Designs/Operational/TwoQuery.lean`).

## Main statements

* `TwoDesignTypicalAllToAll`: one sample of `T ≥ 17 n log (8n/(εδ))` random pairs, with probability at least `1 − δ`.
* `TwoDesignExpanderSweeps`: `R ≥ 50 (Δ/h) log (2n/ε)` blocks that fire every edge (maximum degree `Δ`).
* `TwoDesignBrickworkLine`: one dimension, depth `T ≥ 2 (11.6 L + 26 log (2L/ε) + 1)`.
* `TwoDesignGridRandomSites`: `T ≥ 24 D³ L n + 18 D n log (2n/ε)` random edges of the `D`-dimensional grid of side `L`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real

open Classical in
/-- `TwoDesignTypical` for uniformly random pairs of sites. -/
def TwoDesignTypicalAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε δ : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    17 * n * log (8 * n / (ε * δ)) ≤ T →
    (∑ S : Fin T → Edge n, schedWeight (unifW n) S * if IsStrongTwoDesign q (List.ofFn S) ε then 0 else 1) ≤ δ

/-- Independent blocks, fixed or random, that fire every edge of a graph of maximum degree `Δ` and edge expansion at
least `h`. -/
def TwoDesignExpanderSweeps : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (h ε : ℝ)
    (Bs : List (RandomSchedule n)) (R : ℕ),
    2 ≤ q → 2 ≤ n → MaxDegLe G Δ → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → CoversG G (B.sched ω)) Bs →
    50 * ((Δ : ℝ) / h) * log (2 * n / ε) ≤ R →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      (RandomSchedule.concat Bs).advantage Q₁ Q₂ x ≤ ε

/-- One-dimensional brickwork on `L` sites (`L ^ 1`), `T` layers. The leading term is
improved to `L (q² + 1)/(q² − 1)`, which is `5L/3` for qubits, in `Misc/Designs/Sharpenings/BrickworkSpeed.lean`. -/
def TwoDesignBrickworkLine : Prop :=
  ∀ (L q T M : ℕ) [NeZero q] (σ : ℕ → Fin 1 × Fin 2) (S : Fin M → Edge (L ^ 1)) (ε : ℝ),
    2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder 1 σ → List.ofFn S = brickwork L 1 T σ →
    2 * (11.6 * (L : ℝ) + 26 * log (2 * L / ε) + 1) ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment (L ^ 1) q α), advantage S Q₁ Q₂ x ≤ ε

/-! ## Paths and grids -/

/-- `TwoDesignGridRandom` with the number of edges bounded by `D n`. -/
def TwoDesignGridRandomSites : Prop :=
  ∀ (L D q : ℕ) [NeZero q] (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → (∀ x y, G.Adj x y ↔ gridDAdj L D x y) → 0 < ε → ε ≤ 1 →
    24 * (D : ℝ) ^ 3 * L * (L : ℝ) ^ D + 18 * (D : ℝ) * (L : ℝ) ^ D * log (2 * (L : ℝ) ^ D / ε) ≤ T →
    SErrLe (iidLawW (L ^ D) q (reW G) T) 2 ε

end StrongDesign

end
