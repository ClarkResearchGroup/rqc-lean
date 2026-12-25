import Architectures.Matchings.Complete.MatchingRelDesign
import StrongKDesign.Matching.RelOrderStatement
import StrongKDesign.StrongRelLower

/-!
# The strong relative-error depth of random matchings is linear in the number of sites

For `k ≥ 2` and `0 < ε ≤ 1`, `T` independent random matching layers form a strong `k`-design with two-sided relative
error `ε` only if `T ≥ n / 2`, and always if `T ≥ (2 n k log q + log (1/ε)) / matchRate q`.

The lower bound is `strongRelDepthHalf`, applied to the random schedule `matchSchedule n T`, whose gate lists consist of
`T` layers of disjoint gates. The upper bound is `matchingRelDesign`.

## Main results

* **`matchingRelOrder : MatchingRelOrder`**: both bounds.
-/

namespace StrongKDesign

/-- **Linear depth from both sides**: for `k ≥ 2` and `0 < ε ≤ 1`, `T` independent random matching layers have strong
relative error `ε` at order `k` only if `T ≥ n / 2`, and always if `T ≥ (2 n k log q + log (1/ε)) / matchRate q`. -/
theorem matchingRelOrder : MatchingRelOrder := by
  intro q k n ε hq hk hn hε hε1
  refine ⟨fun T h => ?_, matchingRelDesign q k n ε hq hn hε⟩
  rw [scheduleAvgC_matching] at h
  exact strongRelDepthHalf n q k T ε (matchSchedule n T) hn hq hk hε1 (isLayered_matchSchedule n T) h

end StrongKDesign
