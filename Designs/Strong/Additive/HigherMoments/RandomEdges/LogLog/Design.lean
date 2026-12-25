import Designs.Operational.Graph
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.FromEngine
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.Engine

/-!
# Matched reduction from `k` to `2` with a factor `log log n`, random edges of any connected graph

`engine_decay` (`Designs/Strong/Additive/HigherMoments/RandomEdges/LogLog/Scales/Engine.lean`) inserted into the
assembly of `FromEngine.lean`.

## Main results

* `matchedLogLog_middle`: `T ≥ C (1 + log (1 + log n)) T₂` gates have parallel error at most `τ` in every sector
  `p + p' ≤ k`, if `T₂` gates have `(1, 1)`- and `(2, 0)`-error at most `θ ≤ 1/4`, for every `0 < τ ≤ θ` with
  `log (1/τ) ≤ L log (1/θ)`.
* `matchedLogLog_of_aFwdLe`: if `T₂` gates have parallel error at most `θ ≤ 1/4` in every sector `p + p' ≤ 2`, then
  `T ≥ C (1 + log (1 + log n)) T₂` gates have strong `k`-error at most `θ`, with `C` depending on `q` and `k` only.
* **`randomEdgeMatchedLogLog : RandomEdgeMatchedLogLog`**: the same from a strong 2-design to a strong `k`-design.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The middle at a general target accuracy.** `T ≥ C (1 + log (1 + log n)) T₂` gates have parallel error at most `τ`
in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`- and `(2, 0)`-error at most `θ ≤ 1/4`, for every `0 < τ ≤ θ`
with `log (1/τ) ≤ L log (1/θ)`. The constant `C` depends on `q`, `k` and `L`. -/
theorem matchedLogLog_middle {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) {L : ℝ} (hL : 0 ≤ L) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ τ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      3 ≤ n → 0 < θ → θ ≤ 1 / 4 → 0 < τ → τ ≤ θ → Real.log (1 / τ) ≤ L * Real.log (1 / θ) → G.Connected →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ → ParErrLe (iidLawW n q (reW G) T₂) 2 0 θ →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T → AFwdLe (iidLawW n q (reW G) T) k τ :=
  matchedLogLog_middle_of_engine ScaleChain.engine_decay hq hk hL

/-- **Matched reduction with a factor `log log n` from the parallel 2-error**, random edges of any connected graph. -/
theorem matchedLogLog_of_aFwdLe {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      2 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected → AFwdLe (iidLawW n q (reW G) T₂) 2 θ →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T → SErrLe (iidLawW n q (reW G) T) k θ :=
  matchedLogLog_of_engine ScaleChain.engine_decay hq hk

/-- **Matched reduction with a factor `log log n`, random edges of any connected graph.** -/
theorem randomEdgeMatchedLogLog : RandomEdgeMatchedLogLog := by
  intro q k hq hk
  obtain ⟨C, hC, H⟩ := matchedLogLog_of_aFwdLe hq hk
  refine ⟨C, hC, fun n θ G _ T₂ T hn hθ hθ4 hconn hS hT => ?_⟩
  exact (ApproxDesign.isStrongDesign_reW_iff hn hconn T k _).2
    (H n θ G T₂ T hn hθ hθ4 hconn
      (ApproxDesign.aFwdLe_iidLawW_of_isStrongDesign (by omega) (reW_nonneg G) hS) hT)

end StrongKDesign

end
