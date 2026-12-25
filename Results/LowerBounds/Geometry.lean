import Designs.Graphs.ExpansionStatement
import Designs.Graphs.GridDStatement
import Designs.LowerBounds.NestedCuts.Statement
import Designs.Model.GraphWeightStatement
import Designs.Model.TwoQueries.Statement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Lower bounds from the geometry of the graph

* `GridDBrickworkDepthLower`: brickwork on the `D`-dimensional grid with fewer than `D (L − 1)` layers. The bounded
  quantity `tau` is the largest total variation distance between the distributions of a Pauli operator conjugated by
  the circuit and by a Haar random unitary. If every site is acted on, it is the largest advantage of an experiment
  with one forward and one backward query (`Theorem1Mixed`, proved in the library).
* `RandomEdgeLower`: random edges of any graph; the cases of the complete graph, the star and the path.
* `NestedCutsDesign`: random edges of a graph that is divided into levels, from the number of edges between the
  levels.
-/

noncomputable section

namespace StrongDesign

/-- Brickwork of depth `T < D (L − 1)`, in any order of layers, is too shallow. -/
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

/-- Bounds 1 (cut), 2 (low-degree sites) and 4 (many cuts) on the number `T` of gates, with `E = reE G`. -/
def RandomEdgeForwardBounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ) (ε : ℝ) : Prop :=
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    1 / 24 * ((reE G : ℝ) / reBd G S) * Real.log (1 / ε) ≤ T) ∧
  (∀ (F : Finset (Fin n)) (d : ℕ), (∀ v ∈ F, (Finset.univ.filter fun u => G.Adj v u).card ≤ d) →
    (reE G : ℝ) / (8 * d) * (Real.log F.card - 6) ≤ T) ∧
  (∀ (r b : ℕ) (B : Fin r → Finset (Fin n)), 0 < b → (∀ i, (B i).Nonempty) → (∀ i, B i ≠ Finset.univ) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, reBd G (B i) ≤ b) →
    (reE G : ℝ) / (4 * b) * (Real.log r - 9) ≤ T)

/-- Bound 3 (diameter) on the number `T` of gates: `T ≥ (log 2 / 8) (E / D) diam G` if all degrees are at most `D`. -/
def RandomEdgeDiameterBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : ℕ) : Prop :=
  ∀ D : ℕ, MaxDegLe G D → Real.log 2 / 8 * ((reE G : ℝ) / D) * G.diam ≤ T

/-- **Lower bounds for random edges.** `q ≥ 2`, `k ≥ 2`, `n ≥ 3`, `ε ≤ 1/4`, `T` uniformly random edges of `G`. A
weak `ε`-approximate `k`-design has bounds 1, 2 and 4; a strong one has bounds 1, 2 and 4, and also bound 3 if `G` is
connected. -/
def RandomEdgeLower : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    (IsWeakDesign (randomEdgeLaw q (reW G) T) k ε → RandomEdgeForwardBounds G T ε) ∧
    (IsStrongDesign (randomEdgeLaw q (reW G) T) k ε →
      RandomEdgeForwardBounds G T ε ∧ (G.Connected → RandomEdgeDiameterBound G T))

/-- All pairs of sites, weak design: `T ≥ (n/48) log(1/ε)` and `T ≥ (n/16) (log n − 6)`. -/
def RandomEdgeLowerComplete : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    IsWeakDesign (randomEdgeLaw q (reW (⊤ : SimpleGraph (Fin n))) T) k ε →
      (n : ℝ) / 48 * Real.log (1 / ε) ≤ T ∧ (n : ℝ) / 16 * (Real.log n - 6) ≤ T

/-- Star with any centre `c`, weak design: `T ≥ ((n−1)/24) log(1/ε)` and `T ≥ ((n−1)/8) (log(n−1) − 6)`. -/
def RandomEdgeLowerStar : Prop :=
  ∀ (n q k T : ℕ) (c : Fin n) (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    IsWeakDesign (randomEdgeLaw q (reW (starGraph c)) T) k ε →
      ((n : ℝ) - 1) / 24 * Real.log (1 / ε) ≤ T ∧ ((n : ℝ) - 1) / 8 * (Real.log ((n : ℝ) - 1) - 6) ≤ T

/-- Path, strong design: `T ≥ (log 2 / 16) (n−1)²`. -/
def RandomEdgeLowerPath : Prop :=
  ∀ (n q k T : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (ε : ℝ), 2 ≤ q → 2 ≤ k → 3 ≤ n → ε ≤ 1 / 4 →
    IsStrongDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) k ε →
      Real.log 2 / 16 * ((n : ℝ) - 1) ^ 2 ≤ T

/-- **Nested cuts for strong designs.** If `T` uniformly random edges of `G` form a strong `ε`-approximate `k`-design,
`ε ≤ 1/4`, `k ≥ 2`, then `T ≥ (E / 10) ∑_{f x ≤ i < f y} 1 / B i`. The function `f` changes by at most `1` along every
edge, so it cuts the graph into levels, and `B i > 0` bounds the number of edges between level `i` and level `i + 1`.
-/
def NestedCutsDesign : Prop :=
  ∀ (n q k T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Fin n → ℕ) (B : ℕ → ℝ) (ε : ℝ) (x y : Fin n),
    2 ≤ q → 2 ≤ k → (∀ u v, G.Adj u v → f u ≤ f v + 1) → (∀ i ∈ Finset.Ico (f x) (f y), 0 < B i) →
    (∀ i ∈ Finset.Ico (f x) (f y), (levelE G f i : ℝ) ≤ B i) → ε ≤ 1 / 4 →
    IsStrongDesign (randomEdgeLaw q (reW G) T) k ε →
    (reE G : ℝ) / 10 * ∑ i ∈ Finset.Ico (f x) (f y), 1 / B i ≤ T

end StrongKDesign

end
