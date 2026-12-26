import Designs.Model.MinCutStatement

/-!
# The 2-design count on a graph of bounded degree

Definition only.

* `rgT2Deg`: the 2-design count on a graph of bounded degree and given diameter, bounded in `mc_rgT2Deg`
  (`Designs/Strong/Additive/HigherMoments/RandomEdges/BoundedDegree.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Gates of the bounded-degree `k = 2` seed at accuracy `η` for uniform edges (`w_min = 1/E`) on a graph of
maximum degree `d` and diameter `D`: the threshold of `StrongDesignRandomEdgeDeg`
(`Misc/Designs/StrongDesign/RandomStrongStatement.lean`). -/
def rgT2Deg (n q d E D : ℕ) (lam η : ℝ) : ℕ :=
  ⌈max (((D : ℝ) * Real.log lam + 2 * Real.log (omegaDeg lam d) + Real.log ((n : ℝ) / η)) /
      (cU q lam * kappaB q lam (1 / (E : ℝ)) (omegaDeg lam d)))
    (randSameTimeCut n q (1 / (E : ℝ)) η)⌉₊

end StrongKDesign

end
