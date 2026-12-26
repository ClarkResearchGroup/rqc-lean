import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.Definitions.Designs
import Results.Definitions.ScheduleLaw

/-!
# Random pairs of sites, two queries: the sharp constants for strong additive error (statement)

`n` sites of dimension `q`, `T` independent gates, each on a uniformly random pair of sites. Let
`G = 2 (q² - 1)/(q² + 1)` and `A = (3/2) log n + log (1/ε) + log (700 q)`. For `n ≥ (50 q)²` the circuit is a strong
`ε`-approximate 2-design for every `ε ≤ 1` if `T ≥ n (A + log A) / (G - 8/√n)`.

For fixed `q` and `n → ∞` the leading terms are `(q² + 1)/(2 (q² - 1)) · n ((3/2) log n + log (1/ε))` gates, for qubits
`1.25 n log n + 0.83 n log (1/ε)`. Both constants are those of the lower bound `TwoDesignPairsLower`
(`Results/LowerBounds/TwoDesignsSharp`), `(q² + 1)/(2 (q² - 1)) · n ((3/2) log n + log (1/ε) - ½ log log (2/ε) - 8)`
gates for `ε ≤ 1/8` and `log (2/ε) ≤ n/432`. The other terms are `n log A / G`, at most of order `n log log (n/ε)`,
then `n log (700 q) / G`, and a factor `1 + O(1/√n)`.

`TwoDesignAllToAllHalf` (`Misc/Designs/Sharpenings/PairsStarStatement`) has `4.5 n log (8n/ε)`, for every `n ≥ 2`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real
open ApproxDesign (IsStrongDesign scheduleLaw)

/-- The logarithm in the gate count of `TwoDesignPairsSharp`. -/
def pairsLog (n q : ℕ) (ε : ℝ) : ℝ := 3 / 2 * log n + log (1 / ε) + log (700 * q)

/-- **Uniformly random pairs of sites, strong additive error.** For `n ≥ (50 q)²`, `T ≥ n (A + log A) / (G - 8/√n)`
gates on independent uniformly random pairs are a strong `ε`-approximate 2-design; `A = pairsLog n q ε`. -/
def TwoDesignPairsSharp : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    2 ≤ q → (50 * q) ^ 2 ≤ n → 0 < ε → ε ≤ 1 →
    n * (pairsLog n q ε + log (pairsLog n q ε)) / (2 * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) - 8 / √n) ≤ T →
    IsStrongDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) 2 ε

end StrongDesign

end
