import Designs.Graphs.GridDStatement
import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Strong 2-designs from random edges: specific graphs

Number of gates, each on a uniformly random edge, for a strong `ε`-approximate 2-design:

* `TwoDesignAllToAll`: complete graph, `17 n log (2n/ε)`.
* `TwoDesignStar`: star, `34 (n - 1) log (2n/ε)`.
* `TwoDesignPath`: path, `8 (n - 1)² + 18 (n - 1) log (2n/ε)`.
* `TwoDesignGridRandom`: `D`-dimensional grid of side `L` with `E` edges, `24 D² L E + 18 E log (2n/ε)`.

`TwoDesignHypercube` is not about random edges. It is for the hypercube with whole layers of gates, one layer for each
dimension, where the order of the dimensions may be random or fixed.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign
open Real
open ApproxDesign (IsStrongDesign randomEdgeLaw scheduleLaw)

/-- **All-to-all.** `T ≥ 17 n log (2n/ε)` gates, each on a uniformly random pair of sites, form a strong
`ε`-approximate 2-design. -/
def TwoDesignAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    17 * n * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (unifW n) T) 2 ε

/-- **Hypercube on `n = 2^d` sites.** A block has `d` layers, one for each dimension, in an order that may be fixed or
random; the layer of a dimension has a gate on every edge in that dimension. If at least
`R ≥ 24 (1 + log (n/2)) + 26 log (2n/ε)` of the independent blocks `Bs` are of this kind, the circuit is a strong
`ε`-approximate 2-design. The other blocks are arbitrary. The depth is `d R`, of order `log n · log (n/ε)`. -/
def TwoDesignHypercube : Prop :=
  ∀ (d q : ℕ) [NeZero q] (ε : ℝ) (Bs : List (RandomSchedule (2 ^ d))) (R : ℕ),
    1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → ∃ σ : Equiv.Perm (Fin d), B.sched ω = hcBlock d σ) Bs →
    24 * (1 + log ((2 : ℝ) ^ d / 2)) + 26 * log (2 * (2 : ℝ) ^ d / ε) ≤ R →
    IsStrongDesign (scheduleLaw q (RandomSchedule.concat Bs)) 2 ε

/-- **Star.** `T ≥ 34 (n - 1) log (2n/ε)` uniformly random edges of a star form a strong `ε`-approximate 2-design. -/
def TwoDesignStar : Prop :=
  ∀ (n q : ℕ) [NeZero q] (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    34 * ((n : ℝ) - 1) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW (starGraph c)) T) 2 ε

/-- **Path.** `T ≥ 8 (n - 1)² + 18 (n - 1) log (2n/ε)` uniformly random edges of the path on `n` sites form a strong
`ε`-approximate 2-design. -/
def TwoDesignPath : Prop :=
  ∀ (n q : ℕ) [NeZero q] [DecidableRel (SimpleGraph.pathGraph n).Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    8 * ((n : ℝ) - 1) ^ 2 + 18 * ((n : ℝ) - 1) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) 2 ε

/-- **Grid.** `T ≥ 24 D² L E + 18 E log (2n/ε)` uniformly random edges of the `D`-dimensional grid of side `L` form a
strong `ε`-approximate 2-design; `n = L^D` is the number of sites and `E` the number of edges. -/
def TwoDesignGridRandom : Prop :=
  ∀ (L D q : ℕ) [NeZero q] (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → (∀ x y, G.Adj x y ↔ gridDAdj L D x y) → 0 < ε → ε ≤ 1 →
    24 * (D : ℝ) ^ 2 * L * reE G + 18 * (reE G : ℝ) * log (2 * (L : ℝ) ^ D / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

end StrongDesign

end
