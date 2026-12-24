import PathGap.MainStatement
import PathGap.Main
import StrongKDesign.Middle.PathGapSanity

/-!
# The value of the path gap for local dimension at least three

The library `PathGap` (`HigherMoment/PathGap/`) computes the gap of the path Hamiltonian for `q ≥ 3`. Its definitions
agree with those of `StrongKDesign/Middle/PathGap.lean`, so its value is the value of `StrongKDesign.pathGap`, the
constant in the middle theorems of this library.

## Main results

* `pathGap_eq_pathGap`: `StrongKDesign.pathGap q k = PathGap.pathGap q k`;
* **`pathGap_eq_of_three_le`**: `pathGap q k = (q − 1)² / (q² + 1)` for `q ≥ 3` and `k ≥ 2`;
* `pathGapGe_of_three_le`: the path inequality `PathGapGe q k Δ` with this `Δ`.

For `q = 2` only positivity is proved (`pathGap_pos` in `StrongKDesign/Middle/PathGapPos.lean`).
-/

noncomputable section

namespace StrongKDesign

/-- The two definitions of the path gap agree. -/
theorem pathGap_eq_pathGap (q k : ℕ) : pathGap q k = PathGap.pathGap q k := rfl

/-- **The path gap for `q ≥ 3`** is `(q − 1)² / (q² + 1)` at every order `k ≥ 2`. -/
theorem pathGap_eq_of_three_le {q k : ℕ} (hq : 3 ≤ q) (hk : 2 ≤ k) :
    pathGap q k = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1) :=
  (pathGap_eq_pathGap q k).trans (PathGap.pathGapTheorem q k hq hk)

/-- The path inequality with the constant `(q − 1)² / (q² + 1)`, for `q ≥ 3`, all orders up to `k` and all lengths. -/
theorem pathGapGe_of_three_le {q k : ℕ} (hq : 3 ≤ q) (hk : 2 ≤ k) :
    PathGapGe q k (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) :=
  pathGap_eq_of_three_le hq hk ▸ pathGapGe_pathGap q k

end StrongKDesign

end
