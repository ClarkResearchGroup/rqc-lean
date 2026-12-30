import Designs.Graphs.GridDStatement
import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.TwoQueries.WindowStatement
import Results.Definitions.DesignVariants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Weak `k`-designs with relative error: the factor `log (2k)` and the boundaries of small sets

`RelKDesign` and `RelRandomEdge` (`Results/Weak/Relative/HigherMoments.lean`) use only that every set of sites is
crossed, and their counts contain `k log (2k)`. This file uses that larger sets are crossed more often. A set `A`
counts with `cutCap k A = min(|A|, |Aᶜ|, log (2k))`, and `h` is a constant with `h · cutCap k A ≤` (weight of the edges
across `A`) for every `A`. The count is `(k + log n) / h`, times the largest degree for fixed circuits, plus a term for
`ε`; it has no factor `log (2k)`. All statements assume `k⁸ ≤ qⁿ`, and their constants depend on `q` only (and on the
dimension of the grid).

* `RelRandomEdgeBoundary`: random gates with any distribution of the pairs. For the largest possible `h`, order `k / h`
  gates are necessary, if `k ≥ k₀` and `k² ≤ qⁿ`: this is `RelRandomEdgeBoundaryLower`
  (`Results/LowerBounds/RelativeError.lean`) for the set `A` that determines `h`, if `A` is crossed with probability at
  most `1/2`, and for a single site otherwise. (The second case is not in Lean.) So for `k ≥ log n` and fixed `ε` the
  order is right for every distribution of the pairs.
* `RelRandomPairsLinear`: `C n (k + log (n/ε))` uniformly random pairs of sites. Theorem 1 of Li (arXiv 2612.28380) is
  this bound for qubits and large `n`, without the condition `k⁸ ≤ 2ⁿ`.
* `RelGridRandomEdge`: random edges of a grid in `D` dimensions, `C n ((k + log n) (log 2k)^(1/D) + log (1/ε))` gates.
  The factor `(log 2k)^(1/D)` is necessary: apply `RelRandomEdgeBoundaryLower` to a cube of about `log (2k)` sites.
* `RelWindowsBoundary`: fixed circuits in which every window contains all edges of a graph `G`, in any order. For
  graphs of bounded degree with `cutEdges G A ≥ η min(|A|, |Aᶜ|)` (expanders) order `k + log (n/ε)` windows are enough.
* `RelGridBrickwork`: brickwork on a grid in `D` dimensions with any order of the layers, depth of order
  `(k + log n) (log 2k)^(1/D) + log (1/ε)`. For `D = 1` the theorem `RelBrickworkLinear`
  (`Results/Weak/Relative/HigherMomentsBrickwork.lean`) is better.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign circuitLaw randomEdgeLaw)

/-- **Weak relative-error `k`-designs from random gates, in terms of the boundaries of small sets.** Each gate acts on a
pair of sites drawn independently from a probability distribution `w`. Suppose that a gate has exactly one end in `A`
with probability at least `c > 0` and at least `h · min(|A|, |Aᶜ|, log (2k))`, `h > 0`, for every nonempty proper set
`A` of sites. If `k⁸ ≤ qⁿ`, then `T ≥ C ((k + log n) / h + log(1/ε) / c)` gates form a weak `k`-design with relative
error `ε ≤ 1`. `C` depends on `q` only. -/
def RelRandomEdgeBoundary : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k T : ℕ) (w : Edge n → ℝ) (c h ε : ℝ),
    2 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 → 0 < c → IsCutBoundE w c → 0 < h →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) →
    C * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ T → IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **Uniformly random pairs of sites**: if `k⁸ ≤ qⁿ`, then `T ≥ C n (k + log n + log(1/ε))` gates form a weak
`k`-design with relative error `ε ≤ 1`. `C` depends on `q` only. -/
def RelRandomPairsLinear : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k T : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 →
    C * (n * (k + Real.log n + Real.log (1 / ε))) ≤ T → IsRelativeDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Random edges of a grid.** On the `D`-dimensional grid with `n = L^D` sites, if `k⁸ ≤ qⁿ`, then
`T ≥ C n ((k + log n) (log 2k)^(1/D) + log(1/ε))` uniformly random edges form a weak `k`-design with relative error
`ε ≤ 1`. `C` depends on `q` and `D` only. -/
def RelGridRandomEdge : Prop :=
  ∀ q D : ℕ, 2 ≤ q → 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (L k T : ℕ) (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj] (ε : ℝ),
      2 ≤ L → 1 ≤ k → k ^ 8 ≤ q ^ (L ^ D) → (∀ x y, G.Adj x y ↔ gridDAdj L D x y) → 0 < ε → ε ≤ 1 →
      C * (((L ^ D : ℕ) : ℝ) * ((k + Real.log ((L ^ D : ℕ) : ℝ)) * Real.log (2 * k) ^ ((D : ℝ)⁻¹) +
        Real.log (1 / ε))) ≤ T →
      IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- **Fixed circuits that contain every edge of a graph.** Let `G` be a connected graph with degrees at most `Δ`, and
suppose that at least `h · min(|A|, |Aᶜ|, log (2k))` edges, `h > 0`, lead out of every nonempty proper set `A` of sites.
If `k⁸ ≤ qⁿ`, then every fixed schedule with `K ≥ C (Δ (k + log n) / h + log(1/ε))` disjoint windows, each of which
contains every edge of `G`, is a weak `k`-design with relative error `ε ≤ 1`. The order of the gates in a window is
arbitrary, and there may be any other gates in and between the windows. `C` depends on `q` only. -/
def RelWindowsBoundary : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (n k Δ L K : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Fin L → Edge n) (h ε : ℝ),
      2 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → 0 < h →
      (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutEdges G A) →
      HasWindows S K (CoversG G) → C * (Δ * (k + Real.log n) / h + Real.log (1 / ε)) ≤ K →
      IsRelativeDesign (circuitLaw q S) k ε

/-- **Brickwork on a grid.** On the `D`-dimensional grid with `n = L^D` sites, if `k⁸ ≤ qⁿ`, then `2 D s` layers with
`s ≥ C ((k + log n) (log 2k)^(1/D) + log(1/ε))` form a weak `k`-design with relative error `ε ≤ 1`, for every order `σ`
of the `2 D` layers. `C` depends on `q` and `D` only. -/
def RelGridBrickwork : Prop :=
  ∀ q D : ℕ, 2 ≤ q → 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∀ (L k s : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2),
    2 ≤ L → 1 ≤ k → k ^ 8 ≤ q ^ (L ^ D) → 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
    C * ((k + Real.log ((L ^ D : ℕ) : ℝ)) * Real.log (2 * k) ^ ((D : ℝ)⁻¹) + Real.log (1 / ε)) ≤ s →
    IsRelativeDesign (circuitLaw q (brickwork L D (2 * D * s) σ).get) k ε

end StrongKDesign

end
