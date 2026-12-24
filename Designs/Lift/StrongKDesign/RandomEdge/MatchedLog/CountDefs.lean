import StrongKDesign.RandomEdge.MatchedLog.ConstStatement

/-!
# Gate counts in the matched reduction

Definitions only. The constants of the theorems are in `StrongKDesign/RandomEdge/MatchedLog/ConstStatement.lean`.

* `rcN0`: gates for the ordinary and `Q` sectors on a `c`-edge-connected graph, used in the middle theorems
  `matchedLog_middle` and `matchedLog_middleK`.
* `rgT2Deg`: the 2-design count on a graph of bounded degree and given diameter, bounded in `mc_rgT2Deg`
  (`StrongKDesign/RandomEdge/MatchedLog/SeedLower.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Gates for the ordinary and `Q` sectors on a `c`-edge-connected graph. -/
def rcN0 (n q k E c : ℕ) (Δ θ : ℝ) : ℕ :=
  max (rcNQ n q k E c Δ θ) ⌈(1 + rcAord q k E c Δ) * arbLam n q k θ⌉₊

/-- Gates of the bounded-degree `k = 2` seed at accuracy `η` for uniform edges (`w_min = 1/E`) on a graph of
maximum degree `d` and diameter `D`: the threshold of `StrongDesignRandomEdgeDeg`
(`Misc/StrongDesign/RandomStrongStatement.lean`). -/
def rgT2Deg (n q d E D : ℕ) (lam η : ℝ) : ℕ :=
  ⌈max (((D : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) + Real.log ((n : ℝ) / η)) /
      (cU q lam * kappaB q lam (1 / (E : ℝ)) (omegaDeg lam d)))
    (randSameTimeCut n q (1 / (E : ℝ)) η)⌉₊

end StrongKDesign

end
