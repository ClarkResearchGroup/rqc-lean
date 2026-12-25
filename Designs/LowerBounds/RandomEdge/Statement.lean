import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.VariantStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Graphs.ExpansionStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement

/-!
# Lower bounds on the number of gates for circuits on random edges of a graph: statements

This file imports only Mathlib (through the Statement and Defs files listed above and the files they import) and is
part of the audit surface. The proofs are in `Proof.lean`.

## Setting

`q ≥ 2` is the local dimension, `G` a graph on `n ≥ 3` sites with `E = reE G` edges, and the circuit is `T`
independent Haar gates on `U(q²)`, each on a uniformly random edge of `G` (law `randomEdgeLaw q (reW G) T`). For `k ≥ 2`
and `ε ≤ 1/4`, the hypothesis on the circuit is one of

* `IsWeakDesign _ k ε`: weak `ε`-approximate `k`-design (adaptive queries to `U`);
* `IsStrongDesign _ k ε`: strong `ε`-approximate `k`-design (adaptive queries to `U`, `Uᵀ`, `U†`, `Ū`).

In both the circuit is distinguished from Haar with probability at most `1/2 + ε/2`. For the weak designs the proofs use
only parallel queries (`randomEdgeForwardBounds_of_weakErrLe` in the proof file). All logarithms are natural.

## The bounds

`reBd G S` is the number of edges of `G` with exactly one endpoint in the set of sites `S`.

1. Cut: `T ≥ (1/24) (E / c) log(1/ε)`, `c = reBd G S`, for every nonempty proper set of sites `S`.
2. Low-degree sites: `T ≥ (E / (8 d)) (log |F| − 6)`, for every set of sites `F` whose members have degree at most `d`.
3. Diameter: `T ≥ (log 2 / 8) (E / D) diam G`, `D` an upper bound on all degrees. Needs a strong design and `G` connected.
4. Many cuts: `T ≥ (E / (4 b)) (log r − 9)`, for any `r` pairwise disjoint nonempty proper sets of sites with at most
   `b > 0` boundary edges each.

Bounds 1, 2 and 4 hold for every graph and for weak designs, hence also for strong ones.

## Main statements

* `RandomEdgeForwardBounds G T ε`: bounds 1, 2 and 4 for `T` gates.
* `RandomEdgeDiameterBound G T`: bound 3 for `T` gates.
* `RandomEdgeLower`: a weak design forces 1, 2, 4; a strong design forces 1, 2, 4, and also 3 if `G` is connected.
* `RandomEdgeLowerComplete` (all pairs, weak design): `T ≥ (n/48) log(1/ε)` and `T ≥ (n/16) (log n − 6)`.
* `RandomEdgeLowerStar` (star with any centre, weak design): `T ≥ ((n−1)/24) log(1/ε)` and
  `T ≥ ((n−1)/8) (log(n−1) − 6)`.
* `RandomEdgeLowerPath` (path, strong design): `T ≥ (log 2 / 16) (n−1)²`.
-/

noncomputable section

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

end StrongKDesign

end
