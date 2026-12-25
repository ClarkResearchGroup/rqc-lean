import Designs.Graphs.ExpansionStatement
import Designs.Model.GraphWeightStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong 2-designs from random edges of a graph

Each gate acts on an edge of the graph chosen uniformly at random. `E = reE G` is the number of edges.

* `TwoDesignRandomEdges`: a count from the edge expansion and the edge connectivity.
* `TwoDesignDiam`: `O(E (diam G + log (1/ε)))` gates for maximum degree at most `q²`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open Real
open ApproxDesign (IsStrongDesign randomEdgeLaw)

/-- **Random edges of a graph, count from the edge expansion.** Let every set of at most `n/2` sites `A` have at least
`h |A|` edges leaving it, and let every cut have at least `c` edges. Then
`16 (E/h) (1 + log (max 1 (h n/(2c)))) + 18 (E/c) log (2n/ε)` uniformly random edges form a strong `ε`-approximate
2-design. `h` and `c` may be any lower bounds; for the exact values `h n/(2c) ≥ 1`, so that the maximum has no effect.
-/
def TwoDesignRandomEdges : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) (c : ℕ) (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 1 ≤ c → G.IsEdgeConnected c → 0 < ε → ε ≤ 1 →
    16 * ((reE G : ℝ) / h) * (1 + log (max 1 (h * n / (2 * c)))) +
      18 * ((reE G : ℝ) / c) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- **Random edges of a graph, count from the diameter.** Let the connected graph have maximum degree at most `q²`.
Then `T ≥ C E (diam G + log (1/ε))` uniformly random edges form a strong `ε`-approximate 2-design, with
`C = (q² + 1) mcS q`. -/
def TwoDesignDiam : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
    ((q : ℝ) ^ 2 + 1) * mcS q * ((reE G : ℝ) * (G.diam + log (1 / ε))) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

end StrongDesign

end
