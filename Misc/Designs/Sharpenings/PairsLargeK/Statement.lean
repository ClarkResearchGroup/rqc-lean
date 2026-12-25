import Designs.Model.AllToAllStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from random pairs, sharper constant: statement

* `RandomPairsLargeK`: `14000 · n k log(2k) (log n + 9 log(kq/ε) + 100)` gates on uniformly random pairs of sites, for
  systems that are large compared with `log(1/ε)`. The leading term as `n → ∞` is `14000 · n k log(2k) log n` for every
  local dimension; `RandomEdgeAllToAllConstCasc` has the constant `3 · 10⁷ (1 + log q)²` there and holds for all `n ≥ 2`.
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **All-to-all random circuits, large systems.** Let `q ≥ 2`, `k ≥ 2`, `0 < ε ≤ 1` and
`Λ = log n + 9 log(kq/ε) + 100`. If `n ≥ 100 Λ`, then `T ≥ 14000 · n k log(2k) Λ` gates on uniformly random pairs of
sites form a strong `ε`-approximate `k`-design. -/
def RandomPairsLargeK : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ k → 0 < ε → ε ≤ 1 →
    100 * (Real.log n + 9 * Real.log (k * q / ε) + 100) ≤ n →
      14000 * n * k * Real.log (2 * k) * (Real.log n + 9 * Real.log (k * q / ε) + 100) ≤ T →
        IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

end StrongKDesign

end
