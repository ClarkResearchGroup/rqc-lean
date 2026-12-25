import Architectures.Brickwork.BrickworkK2
import StrongDesign.Brickwork.GridDStatement
import StrongKDesign.Rows.Statement
import StrongKDesign.SweepStatement
import StrongKDesign.Brickwork.Rows.Brick
import StrongKDesign.Graph.Cells.GraphWindow
import StrongKDesign.Middle.SweepMiddle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import StrongKDesign.Rows.Path

/-!
# Sweeps as graph sweeps, and brickwork as copies of one period

Facts about schedules that `Architectures/Sweeps/RowsSharp.lean` uses. The strong `k`-designs from consecutive sweeps
with the constants of `sweepDesignK` are in `Misc/Designs/Architectures/Sweeps/SweepRows.lean`.

## Main results

* `graphSweep_gateGraph`: a `g`-sweep is a graph sweep of its own gate graph.
* `period_eq_zero`: all periods of a brick order are the same gate list.
* `brickwork_eq_replicate`: brickwork of depth `2Ds` is `s` copies of its first period.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick

/-! ## The gate graph of a sweep -/

/-- A `g`-sweep is a graph sweep of the graph of its gates. -/
theorem graphSweep_gateGraph {n g : ℕ} {B : List (Edge n)} (hB : IsGSweep g B) : GraphSweep (gateGraph B) g B := by
  refine ⟨⟨hB, fun u v huv => ?_⟩, fun e he => ?_⟩
  · obtain ⟨⟨e, he, hs⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huv
    exact ⟨e, he, hs.symm⟩
  · exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨e, he, rfl⟩, e.2⟩

/-! ## Brickwork -/

/-- All periods of a brick order are the same gate list. -/
theorem period_eq_zero {L D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (j : ℕ) :
    period L D σ j = period L D σ 0 := by
  have h : ∀ j t, σ (2 * D * j + t) = σ t := by
    intro j
    induction j with
    | zero => intro t; simp
    | succ j ih =>
      intro t
      rw [show 2 * D * (j + 1) + t = (2 * D * j + t) + 2 * D by ring, hσ.1, ih]
  unfold period
  rw [List.range'_eq_map_range, List.range'_eq_map_range, List.flatMap_map, List.flatMap_map]
  simp only [h]

/-- Brickwork of depth `2Ds` is `s` copies of its first period. -/
theorem brickwork_eq_replicate {L D : ℕ} {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (s : ℕ) :
    brickwork L D (2 * D * s) σ = (List.replicate s (period L D σ 0)).flatten := by
  induction s with
  | zero => simp [brickwork]
  | succ s ih =>
    rw [List.replicate_succ', List.flatten_append, ← ih, List.flatten_singleton, ← period_eq_zero hσ s, brickwork,
      brickwork, period, List.range_eq_range', List.range_eq_range', ← List.flatMap_append,
      show 2 * D * (s + 1) = 2 * D * s + 2 * D by ring, ← List.range'_append]
    simp

end StrongKDesign

end
