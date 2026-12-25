import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.EngineCore
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Weights

/-!
# The entropy theorem on scales

The Bell weights of `exists_weightHyp` (`Weights.lean`) satisfy the hypothesis of
`engine_decay_of_weightHyp` (`EngineCore.lean`).

## Main results

* **`engine_decay`**: for `DecayData d G` on a connected graph with `n` sites, `E` edges and minimum cut at least `c`,
  one has `y N ≤ v` for every `N ≥ C (X (1 + log (1 + log n)) + (E/c) (1 + log K + log (1/v)))`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-- **Decay of the global entropy.** For all valid constants `d` there are `CK` and `C` such that for every connected
graph and every `DecayData` with the constants `d`, `y N ≤ v` for
`N ≥ C (X (1 + log (1 + log n)) + (E/c) (1 + log K + log (1/v)))`. Here `c` is a lower bound on all cuts, `E` is the
number of edges, `K ≤ n/4` is a size cut-off with `K ≥ CK (1 + log n + log (1/v))`, and `X` bounds `E/c` and
`(E/κ) log |classes G κ|` for all `c ≤ κ ≤ E`. -/
theorem engine_decay (d : DC) (hd : d.Valid) : ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Y : DecayData d G) (c K : ℕ) (v X : ℝ),
      3 ≤ n → G.Connected → 1 ≤ c → (∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) →
      c * n ≤ 2 * G.edgeFinset.card → 0 < v → v ≤ 1 →
      CK * (1 + Real.log n + Real.log (1 / v)) ≤ K → 4 * K ≤ n →
      (∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
        (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X) →
      (G.edgeFinset.card : ℝ) / c ≤ X → ∀ N : ℕ,
      C * (X * (1 + Real.log (1 + Real.log n)) +
        (G.edgeFinset.card : ℝ) / c * (1 + Real.log K + Real.log (1 / v))) ≤ N → Y.y N ≤ v :=
  engine_decay_of_weightHyp d hd (exists_weightHyp d hd)

end StrongKDesign.ScaleChain

end
