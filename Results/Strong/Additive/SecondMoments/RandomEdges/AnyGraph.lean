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

/-- Uniformly random edges of a graph with edge expansion at least `h` and at least `c` edges across every cut. For the
exact values `h n / (2c) ≥ 1`; the maximum with `1` is there because `h` and `c` may be any lower bounds. -/
def TwoDesignRandomEdges : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) (c : ℕ) (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 1 ≤ c → G.IsEdgeConnected c → 0 < ε → ε ≤ 1 →
    16 * ((reE G : ℝ) / h) * (1 + log (max 1 (h * n / (2 * c)))) +
      18 * ((reE G : ℝ) / c) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- Uniformly random edges of a connected graph of maximum degree at most `q²`: `O(E (diam G + log (1/ε)))` gates,
with a constant that depends on `q` only. -/
def TwoDesignDiam : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
    ((q : ℝ) ^ 2 + 1) * mcS q * ((reE G : ℝ) * (G.diam + log (1 / ε))) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

end StrongDesign

end
