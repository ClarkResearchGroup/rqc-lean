import StrongKDesign.RandomEdge.MatchedLog.Main
import StrongKDesign.RandomEdge.Exp.IntervalW
import StrongKDesign.RandomEdge.MatchedLog.Arith
import StrongKDesign.RandomEdge.MatchedLog.CutOrdinary
import StrongKDesign.RandomEdge.MatchedLog.CutQSector
import Misc.StrongKDesign.RandomEdge.MatchedLog.Degree
import StrongKDesign.RandomEdge.MatchedLog.Filter
import StrongKDesign.RandomEdge.MatchedLog.SectorStep
import StrongKDesign.RandomEdge.MatchedLog.SmallN
import StrongKDesign.RandomEdge.MatchedLog.TwoSites
import StrongKDesign.Middle.PathGapPos
import Misc.StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import Misc.StrongKDesign.RandomEdge.MatchedLog.Statement

/-!
# Matched reduction with an additive `log n` for random edges of any connected graph: proofs: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/Main.lean`; what the main line still uses is there.

## Main declarations

* **`randomEdgeMatchedLog : RandomEdgeMatchedLog`**: `T ≥ C (T₂ + (E/c) log n)` gates have strong `k`-error at most
  `θ` if `T₂` gates have strong 2-error at most `θ ≤ 1/4`, with `C` depending on `q` and `k` only.
* **`randomEdgeMatchedDegAny : RandomEdgeMatchedDegAny`**: `T ≥ C T₂` gates suffice at maximum degree at most `D`, with
  `C` depending on `q`, `k` and `D` only.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

/-- **Matched reduction with an additive `log n`, random edges of any connected graph.** -/
theorem randomEdgeMatchedLog : RandomEdgeMatchedLog := fun q k hq hk =>
  ⟨matchedLogC q k, matchedLogC_pos hq (by omega) (pathGap_pos hq (by omega)), randomEdgeMatchedLogConst q k hq hk⟩

/-- **Matched reduction at any bounded degree, explicit constant.** -/
theorem randomEdgeMatchedDegAnyConst : RandomEdgeMatchedDegAnyConst := by
  intro q k D hq hk n θ G _ T₂ T hn hθ hθ4 hconn hD hS hT
  have hΔ : 0 < pathGap q k := pathGap_pos hq (by omega)
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn
  refine randomEdgeMatchedLogConst q k hq hk n c θ G T₂ T hn hθ hθ4 hconn hc hS (le_trans ?_ hT)
  rw [matchedDegC, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (matchedLogC_pos hq (by omega) hΔ).le
  linarith [ml_div_mul_log_le hq hn hconn hc hD hθ hθ4 hS]

/-- **Matched reduction at any bounded degree.** -/
theorem randomEdgeMatchedDegAny : RandomEdgeMatchedDegAny := fun q k D hq hk =>
  ⟨matchedDegC q k D, mul_pos (matchedLogC_pos hq (by omega) (pathGap_pos hq (by omega))) (by positivity),
    randomEdgeMatchedDegAnyConst q k D hq hk⟩

end StrongKDesign

end
