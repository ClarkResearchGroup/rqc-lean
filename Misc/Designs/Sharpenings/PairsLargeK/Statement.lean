import Designs.Model.AllToAllStatement
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from uniformly random pairs of sites: explicit constants (statement)

`T` independent gates, each on a uniformly random pair of the `n` sites, with the best gate count we have for every `n ≥ 2`. With
`Λ = log n + 9 log(kq/ε) + 100` it is

* `600 n k log q (n + Λ)` for every `n`, small if there are few sites;
* `14000 n k log(2k) Λ` if `n ≥ 100 Λ`. The leading term as `n → ∞` is `14000 n k log(2k) log n` for every local dimension `q`.

`pairsKCount` is the smaller of the bounds that apply. It is at most `14000 n k (log(2k) + 4.4 log q) Λ` for every `n`
(`pairsKCount_le` in `Proof.lean`).

`RandomEdgeAllToAllConstCasc` (`Results/Strong/Additive/HigherMoments/RandomEdges/Architectures.lean`) has the same order in `n`, `k`
and `ε`, a larger constant and a short proof from the theorem for edge expansion. For `k = 2` see `TwoDesignPairsSharp`
(`Misc/Designs/Sharpenings/PairsStrong/Statement.lean`, many sites, the best possible constants) and `TwoDesignAllToAllHalf`
(`Misc/Designs/Sharpenings/PairsStarStatement.lean`, every `n`).
-/

noncomputable section

namespace StrongKDesign

open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- The logarithm `Λ = log n + 9 log(kq/ε) + 100` in the gate count `pairsKCount`. -/
def pairsKLog (q k n : ℕ) (ε : ℝ) : ℝ := Real.log n + 9 * Real.log (k * q / ε) + 100

/-- The gate count for uniformly random pairs of sites: `600 n k log q (n + Λ)`, or `14000 n k log(2k) Λ` if this is smaller and
`n ≥ 100 Λ`. -/
def pairsKCount (q k n : ℕ) (ε : ℝ) : ℝ :=
  if 100 * pairsKLog q k n ε ≤ n then
    min (14000 * n * k * Real.log (2 * k) * pairsKLog q k n ε) (600 * n * k * Real.log q * (n + pairsKLog q k n ε))
  else 600 * n * k * Real.log q * (n + pairsKLog q k n ε)

/-- **All-to-all random circuits.** For `q, k, n ≥ 2` and `0 < ε ≤ 1`, `T ≥ pairsKCount q k n ε` gates on uniformly random pairs
of sites form a strong `ε`-approximate `k`-design. -/
def KDesignPairsSharp : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    pairsKCount q k n ε ≤ T → IsStrongDesign (randomEdgeLaw q (unifW n) T) k ε

end StrongKDesign

end
