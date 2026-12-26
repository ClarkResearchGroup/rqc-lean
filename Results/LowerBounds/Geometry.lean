import Designs.Graphs.ExpansionStatement
import Designs.Graphs.GridDStatement
import Designs.LowerBounds.NestedCuts.Statement
import Designs.Model.GraphWeightStatement
import Designs.Model.LayeredSweepStatement
import Designs.Model.TwoQueries.Statement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Lower bounds from the geometry of the graph

* `GridDBrickworkDepthLower`: brickwork on the `D`-dimensional grid with fewer than `D (L − 1)` layers. The bounded
  quantity `tau` is the largest total variation distance between the distributions of a Pauli operator conjugated by
  the circuit and by a Haar random unitary. If every site is acted on by a gate, `tau S` is the largest advantage of
  an experiment with one forward query (`U` or `Uᵀ`) and one backward query (`U†` or `Ū`) whose last query is `U†` or
  `Uᵀ`; `tau (rev S)` is the same for last query `U` or `Ū` (`Theorem1Mixed`,
  `Designs/Model/TwoQueries/Statement.lean`).
* `RandomEdgeLower`: random edges of any graph, from its cuts and degrees (weak designs) and its diameter (strong
  designs); `RandomEdgeLowerComplete`, `RandomEdgeLowerStar` (weak) and `RandomEdgeLowerPath` (strong) are special
  cases.
* `NestedCutsDesign`: strong designs from random edges of a graph with several small cuts in a row, for example a
  chain of cliques joined by single edges.
* `StarSweepsLower`: one fixed sweep of the star, repeated. A strong design needs a number of sweeps of order `n`,
  although the diameter is `2`.
-/

noncomputable section

namespace StrongDesign

/-- **Brickwork on the `D`-dimensional grid of side `L` needs at least `D (L − 1)` layers**, `k = 2`. For fewer
layers, of any types and in any order, `tau ≥ 1 − 1/q²` for the circuit and for the circuit with the reversed
schedule. If every site is acted on by a gate, some experiment with one forward and one backward query (in either
order) therefore has advantage at least `1 − 1/q² ≥ 3/4`, so the circuit is not a strong 2-design with error below
`1 − 1/q²`. -/
def GridDBrickworkDepthLower : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)), 2 ≤ q →
    List.ofFn S = brickwork L D T σ → T < D * (L - 1) →
      1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) S ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ tau (q := q) (rev S)

end StrongDesign

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsWeakDesign randomEdgeLaw)

/-- The number of edges of `G` with exactly one endpoint in `S`: adjacent pairs `(x, y)` with `x ∈ S`, `y ∉ S`. -/
def reBd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card

/-- Three lower bounds on the number `T` of uniformly random edges of `G`, with `E = reE G` edges in total. They hold
already for queries to `U` only.

* Cut: `T ≥ (1/4) (E/b) log(1/ε)` if `b` edges leave some nonempty proper set of sites.
* Low degree: `T ≥ (E/(4d)) (log m − 9)` if `m` sites have at most `d` neighbours each.
* Many cuts: `T ≥ (E/(4b)) (log r − 9)` if there are `r` disjoint nonempty proper sets of sites with at most `b` edges
  leaving each.

A quotient with denominator `0` is `0` in Lean, so the first two bounds say nothing for `b = 0` or `d = 0`. -/
def RandomEdgeForwardBounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ) (ε : ℝ) : Prop :=
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    1 / 4 * ((reE G : ℝ) / reBd G S) * Real.log (1 / ε) ≤ T) ∧
  (∀ (F : Finset (Fin n)) (d : ℕ), (∀ v ∈ F, (Finset.univ.filter fun u => G.Adj v u).card ≤ d) →
    (reE G : ℝ) / (4 * d) * (Real.log F.card - 9) ≤ T) ∧
  (∀ (r b : ℕ) (B : Fin r → Finset (Fin n)), 0 < b → (∀ i, (B i).Nonempty) → (∀ i, B i ≠ Finset.univ) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, reBd G (B i) ≤ b) →
    (reE G : ℝ) / (4 * b) * (Real.log r - 9) ≤ T)

/-- Diameter bound on the number `T` of gates: `T ≥ (log 2 / 4) (E/D) diam G` if all degrees are at most `D`. -/
def RandomEdgeDiameterBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ) : Prop :=
  ∀ D : ℕ, MaxDegLe G D → Real.log 2 / 4 * ((reE G : ℝ) / D) * G.diam ≤ T

/-- **Lower bounds for random edges of any graph.** Let `T` uniformly random edges of `G` form an `ε`-approximate
`k`-design with additive error `ε ≤ 1/4`, `k ≥ 2`, `q ≥ 2`, `n ≥ 3`. A weak design satisfies the cut, low-degree and
many-cuts bounds of `RandomEdgeForwardBounds`. A strong design satisfies them too, and also the diameter bound if `G`
is connected. -/
def RandomEdgeLower : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    (IsWeakDesign (randomEdgeLaw q (reW G) T) k ε → RandomEdgeForwardBounds G T ε) ∧
    (IsStrongDesign (randomEdgeLaw q (reW G) T) k ε →
      RandomEdgeForwardBounds G T ε ∧ (G.Connected → RandomEdgeDiameterBound G T))

/-- **Random pairs of sites.** If `T` gates on uniformly random pairs form a weak `k`-design with additive error
`ε ≤ 1/4`, `k ≥ 2`, `n ≥ 3`, then `T ≥ (n/8) log(1/ε)` and `T ≥ (n/8) (log n − 9)`. -/
def RandomEdgeLowerComplete : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    IsWeakDesign (randomEdgeLaw q (reW (⊤ : SimpleGraph (Fin n))) T) k ε →
      (n : ℝ) / 8 * Real.log (1 / ε) ≤ T ∧ (n : ℝ) / 8 * (Real.log n - 9) ≤ T

/-- **Random edges of a star** with any centre `c`. If `T` of them form a weak `k`-design with additive error
`ε ≤ 1/4`, `k ≥ 2`, `n ≥ 3`, then `T ≥ ((n−1)/4) log(1/ε)` and `T ≥ ((n−1)/4) (log(n−1) − 9)`. -/
def RandomEdgeLowerStar : Prop :=
  ∀ (n q k T : ℕ) (c : Fin n) (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    IsWeakDesign (randomEdgeLaw q (reW (starGraph c)) T) k ε →
      ((n : ℝ) - 1) / 4 * Real.log (1 / ε) ≤ T ∧ ((n : ℝ) - 1) / 4 * (Real.log ((n : ℝ) - 1) - 9) ≤ T

/-- **Random edges of a path.** If `T` of them form a strong `k`-design with additive error `ε ≤ 1/4`, `k ≥ 2`,
`n ≥ 3`, then `T ≥ (log 2 / 8) (n−1)²`. -/
def RandomEdgeLowerPath : Prop :=
  ∀ (n q k T : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    IsStrongDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε →
      Real.log 2 / 8 * ((n : ℝ) - 1) ^ 2 ≤ T

/-- **Random edges of a graph with several small cuts in a row.** Assign to every site a level `f`, a natural number
that changes by at most `1` along every edge of `G`, and let at most `B i > 0` edges join the levels `i` and `i + 1`.
If `T` uniformly random edges of `G` form a strong `k`-design with additive error `ε ≤ 1/4`, `k ≥ 2`, then
`T ≥ (log 2 / 3) E ∑_{f x ≤ i < f y} 1 / B i` for any two sites `x` and `y`, where `E` is the number of edges. The sum
is empty if `f y ≤ f x`. -/
def NestedCutsDesign : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (B : ℕ → ℝ) (ε : ℝ) (x y : Fin n),
    2 ≤ q → 2 ≤ k → (∀ u v, G.Adj u v → f u ≤ f v + 1) → (∀ i ∈ Finset.Ico (f x) (f y), 0 < B i) →
    (∀ i ∈ Finset.Ico (f x) (f y), (levelE G f i : ℝ) ≤ B i) → ε ≤ 1 / 4 →
    IsStrongDesign (randomEdgeLaw q (reW G) T) k ε →
    Real.log 2 / 3 * (reE G : ℝ) * ∑ i ∈ Finset.Ico (f x) (f y), 1 / B i ≤ T

/-- **One sweep of the star, repeated.** Let `B₀` have every edge of the star with centre `c` once, in any order, and
no other gates. If `R` repetitions of `B₀` form a strong `k`-design with additive error `ε`, `k ≥ 2`, `q ≥ 2`, `n ≥ 2`,
then `R ≥ (1 − 1/q² − ε) (n − 1) / q²`, that is `R ≥ (3/4 − ε) (n − 1) / 4` for qubits. A sweep has `n − 1` gates, so
the number of gates is of order `n²`. The number `χ` of layers in `LayeredSweep` is arbitrary. The bound is for one
sweep repeated, not for sweeps in changing orders. -/
def StarSweepsLower : Prop :=
  ∀ (n q k χ : ℕ) (c : Fin n) (B₀ : List (Edge n)) (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
    2 ≤ n → 2 ≤ q → 2 ≤ k → LayeredSweep (starGraph c) χ B₀ →
    List.ofFn S = (List.replicate R B₀).flatten →
    IsStrongDesign (ApproxDesign.circuitLaw q S) k ε →
      (1 - 1 / (q : ℝ) ^ 2 - ε) * ((n : ℝ) - 1) / (q : ℝ) ^ 2 ≤ R

end StrongKDesign

end
