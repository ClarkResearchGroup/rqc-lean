import Misc.Designs.StrongKDesign.Middle.PathGap
import PathGap.Main
import PathGap.Qubit.Full

/-!
# The value of `pathGap q k`

The library `PathGap` (`HigherMoment/PathGap/`) computes the gap of the path Hamiltonian for every local dimension
`q ≥ 2`. Its definitions agree with those of `Designs/Model/PathGapStatement.lean`, so its value is the value of
`StrongKDesign.pathGap`.

## Main results

* `pathGap_eq_pathGap`: `StrongKDesign.pathGap q k = PathGap.pathGap q k`;
* **`pathGap_eq`**: `pathGap q k = (q − 1)² / (q² + 1)` for `q ≥ 2` and `k ≥ 2`; it does not depend on `k`.

The main line uses the inequality `pathGapGe_value` (`Designs/KCopies/Step2GatesToRegion/PathGapValue.lean`), which
holds for every `k`.
-/

noncomputable section

namespace StrongKDesign

/-- The two definitions of the path gap agree. -/
theorem pathGap_eq_pathGap (q k : ℕ) : pathGap q k = PathGap.pathGap q k := rfl

/-- **The path gap** is `(q − 1)² / (q² + 1)` for every `q ≥ 2` and every order `k ≥ 2`. -/
theorem pathGap_eq {q k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) :
    pathGap q k = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) := by
  rcases hq.eq_or_lt with rfl | h3
  · refine (pathGap_eq_pathGap 2 k).trans ((PathGap.Qubit.qubitPathGapTheorem k hk).trans ?_)
    norm_num
  · exact (pathGap_eq_pathGap q k).trans (PathGap.pathGapTheorem q k h3 hk)

end StrongKDesign

end
