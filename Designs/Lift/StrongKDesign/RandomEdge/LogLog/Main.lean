import StrongKDesign.RandomEdge.LogLog.MainOfEngine
import StrongKDesign.Tools.ScaleChain.Engine

/-!
# Matched reduction from `k` to `2` with a factor `log log n`, random edges of any connected graph

`engine_decay` (`StrongKDesign/Tools/ScaleChain/Engine.lean`) inserted into the assembly of
`StrongKDesign/RandomEdge/LogLog/MainOfEngine.lean`.

## Main results

* `matchedLogLog_middle`: `T ≥ C (1 + log (1 + log n)) T₂` gates have parallel error at most `kTheta 136 θ k` in every
  sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`- and `(2, 0)`-error at most `θ ≤ 1/4`.
* **`randomEdgeMatchedLogLog : RandomEdgeMatchedLogLog`**: if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, then
  `T ≥ C (1 + log (1 + log n)) T₂` gates have strong `k`-error at most `θ`, with `C` depending on `q` and `k` only.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **The middle at the accuracy of the ladder.** `T ≥ C (1 + log (1 + log n)) T₂` gates have parallel error at most
`kTheta 136 θ k` in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`- and `(2, 0)`-error at most `θ ≤ 1/4`. -/
theorem matchedLogLog_middle {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      3 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ → ParErrLe (iidLawW n q (reW G) T₂) 2 0 θ →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T → AFwdLe (iidLawW n q (reW G) T) k (kTheta 136 θ k) :=
  matchedLogLog_middle_of_engine ScaleChain.engine_decay hq hk

/-- **Matched reduction with a factor `log log n`, random edges of any connected graph.** -/
theorem randomEdgeMatchedLogLog : RandomEdgeMatchedLogLog :=
  randomEdgeMatchedLogLog_of_engine ScaleChain.engine_decay

end StrongKDesign

end
