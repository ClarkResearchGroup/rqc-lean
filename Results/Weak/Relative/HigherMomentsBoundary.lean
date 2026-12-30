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
across `A`) for every `A`. The count is `(k + log n) / h` plus a term for `ε`; it has no factor `log (2k)`. All
statements assume `k⁸ ≤ qⁿ`. Their constants are explicit multiples of `log q`, and of `D² log q` on a grid in `D`
dimensions; only those of `RelRandomEdgeOrder` are not explicit.

The upper bounds in this file follow from `RelIndependentSteps` (`Results/Weak/Relative/HigherMoments.lean`).

* `RelRandomEdgeBoundary`: random gates with any distribution of the pairs.
* `RelRandomEdgeOrder`: for `k ≥ log n` this count has the exact order, for every distribution of the pairs:
  `k / h + log (1/ε) / c` gates are enough and are necessary, up to constants, if `h` and `c` are chosen as large as
  possible. The lower bound comes from `RelRandomEdgeBoundaryLower` (`Results/LowerBounds/RelativeError.lean`).
* `RelRandomEdgeMatchedCut`: if `T₂` random gates form a weak `2`-design with additive error, then
  `8 · 10⁶ log(q) ((k + log n) / h + T₂)` gates form a weak `k`-design with relative error.
* `RelRandomPairsLinear`: `2 · 10⁶ log(q) n (k + log (n/ε))` uniformly random pairs of sites. Theorem 1 of Li (arXiv
  2612.28380) is a bound of this order for qubits and large `n`, without the condition `k⁸ ≤ 2ⁿ`.
* `RelGridRandomEdge`: random edges of a grid in `D` dimensions,
  `4 · 10⁶ D² log(q) n ((k + log n) (log 2k)^(1/D) + log (1/ε))` gates. The factor `(log 2k)^(1/D)` is necessary: apply
  `RelRandomEdgeBoundaryLower` to a cube of about `log (2k)` sites.
* `RelWindowsBoundary`: fixed circuits. A window is good if enough of its gates lead out of every set of sites, compared
  with the number of gates at a site; repeated gates count separately, and the windows may be different. For graphs of
  bounded degree with `cutEdges G A ≥ η min(|A|, |Aᶜ|)` (expanders) order `k + log (n/ε)` windows are enough.
* `RelGridBrickwork`: brickwork on a grid in `D` dimensions with any order of the layers, depth of order
  `(k + log n) (log 2k)^(1/D) + log (1/ε)`. For `D = 1` the theorem `RelBrickworkLinear`
  (`Results/Weak/Relative/HigherMomentsBrickwork.lean`) is better.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign IsWeakDesign circuitLaw randomEdgeLaw)

/-- **Weak relative-error `k`-designs from random gates, in terms of the boundaries of small sets.** Each gate acts on a
pair of sites drawn independently from a probability distribution `w`. Suppose that a gate has exactly one end in `A`
with probability at least `c > 0` and at least `h · min(|A|, |Aᶜ|, log (2k))`, `h > 0`, for every nonempty proper set
`A` of sites. If `k⁸ ≤ qⁿ`, then `T ≥ 2 · 10⁶ log(q) ((k + log n) / h + log(1/ε) / c)` gates form a weak `k`-design
with relative error `ε ≤ 1`. -/
def RelRandomEdgeBoundary : Prop :=
  ∀ (q n k T : ℕ) (w : Edge n → ℝ) (c h ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 → 0 < c →
    IsCutBoundE w c → 0 < h →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) →
    2 * 10 ^ 6 * Real.log q * ((k + Real.log n) / h + Real.log (1 / ε) / c) ≤ T →
    IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **Random gates: the exact order of the number of gates.** There are an absolute constant `c₁ > 0` and a `k₀`, and
for every `q ≥ 2` a constant `C`, with the following property. Let `w` be a probability distribution on the pairs of
`n ≥ 3` sites, let `c > 0` be the smallest probability `cutW w A` that a gate has exactly one end in `A`, over the
nonempty proper sets `A`, and let `h` be the smallest value of `cutW w A / min(|A|, |Aᶜ|, log (2k))`. If `k ≥ k₀`,
`k ≥ log n`, `k⁸ ≤ qⁿ` and `0 < ε ≤ 1`, then `C (k / h + log(1/ε) / c)` gates form a weak `k`-design with relative error
`ε`, and fewer than `c₁ (k / h + log(1/ε) / c)` gates do not. -/
def RelRandomEdgeOrder : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ k₀ : ℕ, ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (w : Edge n → ℝ) (c h ε : ℝ),
    3 ≤ n → k₀ ≤ k → Real.log n ≤ k → k ^ 8 ≤ q ^ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < ε → ε ≤ 1 → 0 < c →
    IsLeast {x | ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ x = cutW w A} c →
    IsLeast {x | ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ x = cutW w A / cutCap k A} h →
    (∀ T : ℕ, C * (k / h + Real.log (1 / ε) / c) ≤ T → IsRelativeDesign (randomEdgeLaw q w T) k ε) ∧
    (∀ T : ℕ, IsRelativeDesign (randomEdgeLaw q w T) k ε → c₁ * (k / h + Real.log (1 / ε) / c) ≤ T)

/-- **Random gates: from `2`-designs to `k`-designs.** Let `w` be a probability distribution on the pairs of `n ≥ 3`
sites, and suppose that `T₂` random gates form a weak `2`-design with additive error `ε ≤ 1/4`. If
`h · min(|A|, |Aᶜ|, log (2k)) ≤ cutW w A`, `h > 0`, for every nonempty proper set `A` and `k⁸ ≤ qⁿ`, then
`T ≥ 8 · 10⁶ log(q) ((k + log n) / h + T₂)` gates form a weak `k`-design with relative error `ε`. -/
def RelRandomEdgeMatchedCut : Prop :=
  ∀ (q n k T₂ T : ℕ) (w : Edge n → ℝ) (h ε : ℝ),
    2 ≤ q → 3 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 / 4 → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < h →
    (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ cutW w A) →
    IsWeakDesign (randomEdgeLaw q w T₂) 2 ε → 8 * 10 ^ 6 * Real.log q * ((k + Real.log n) / h + T₂) ≤ T →
    IsRelativeDesign (randomEdgeLaw q w T) k ε

/-- **Uniformly random pairs of sites**: if `k⁸ ≤ qⁿ`, then `T ≥ 2 · 10⁶ log(q) n (k + log n + log(1/ε))` gates form a
weak `k`-design with relative error `ε ≤ 1`. -/
def RelRandomPairsLinear : Prop :=
  ∀ (q n k T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 →
    2 * 10 ^ 6 * Real.log q * (n * (k + Real.log n + Real.log (1 / ε))) ≤ T →
    IsRelativeDesign (randomEdgeLaw q (unifW n) T) k ε

/-- **Random edges of a grid.** On the `D`-dimensional grid with `n = L^D` sites, if `k⁸ ≤ qⁿ`, then
`T ≥ 4 · 10⁶ D² log(q) n ((k + log n) (log 2k)^(1/D) + log(1/ε))` uniformly random edges form a weak `k`-design with
relative error `ε ≤ 1`. -/
def RelGridRandomEdge : Prop :=
  ∀ (q D L k T : ℕ) (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj] (ε : ℝ), 2 ≤ q → 1 ≤ D → 2 ≤ L → 1 ≤ k →
    k ^ 8 ≤ q ^ (L ^ D) → (∀ x y, G.Adj x y ↔ gridDAdj L D x y) → 0 < ε → ε ≤ 1 →
    4 * 10 ^ 6 * D ^ 2 * Real.log q * (((L ^ D : ℕ) : ℝ) * ((k + Real.log ((L ^ D : ℕ) : ℝ)) *
      Real.log (2 * k) ^ ((D : ℝ)⁻¹) + Real.log (1 / ε))) ≤ T →
    IsRelativeDesign (randomEdgeLaw q (reW G) T) k ε

/-- The gate list `W` has boundary at least `h`: for every nonempty proper set `A` of sites the gates of `W` can be
given weights `x i ≥ 0`, which may depend on `A`, such that the gates at every site have total weight at most `1`, and
the gates with exactly one end in `A` have total weight at least `h · min(|A|, |Aᶜ|, log (2k))`. Repeated gates count
separately. If every site has at most `Δ ≥ 1` gates, then the weights `1/Δ` satisfy the condition on the sites. -/
def HasBoundary {n : ℕ} (k : ℕ) (h : ℝ) (W : List (Edge n)) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ x : Fin W.length → ℝ, (∀ i, 0 ≤ x i) ∧
    (∀ v : Fin n, ∑ i with (W.get i).1.1 = v ∨ (W.get i).1.2 = v, x i ≤ 1) ∧
    h * cutCap k A ≤ ∑ i with IsConflict A (W.get i), x i

/-- **Fixed circuits, in terms of the gates across the boundaries of small sets.** If `k⁸ ≤ qⁿ`, then every fixed
schedule with `K ≥ 2 · 10⁶ log(q) ((k + log n) / h + log(1/ε))` disjoint windows, each of which has boundary at least
`h > 0` (`HasBoundary`), is a weak `k`-design with relative error `ε ≤ 1`. The windows may be different from each other,
the order of the gates in a window is arbitrary, and there may be any other gates in and between the windows.

Example: if every window contains every edge of a connected graph with degrees at most `Δ`, in which at least
`η · min(|A|, |Aᶜ|, log (2k))` edges lead out of every `A`, then `h = η / Δ`. -/
def RelWindowsBoundary : Prop :=
  ∀ (q n k L K : ℕ) (S : Fin L → Edge n) (h ε : ℝ),
    2 ≤ q → 2 ≤ n → 1 ≤ k → k ^ 8 ≤ q ^ n → 0 < ε → ε ≤ 1 → 0 < h → HasWindows S K (HasBoundary k h) →
    2 * 10 ^ 6 * Real.log q * ((k + Real.log n) / h + Real.log (1 / ε)) ≤ K → IsRelativeDesign (circuitLaw q S) k ε

/-- **Brickwork on a grid.** On the `D`-dimensional grid with `n = L^D` sites, if `k⁸ ≤ qⁿ`, then `2 D s` layers with
`s ≥ 8 · 10⁶ D² log(q) ((k + log n) (log 2k)^(1/D) + log(1/ε))` form a weak `k`-design with relative error `ε ≤ 1`, for
every order `σ` of the `2 D` layers. -/
def RelGridBrickwork : Prop :=
  ∀ (q D L k s : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2),
    2 ≤ q → 1 ≤ D → 2 ≤ L → 1 ≤ k → k ^ 8 ≤ q ^ (L ^ D) → 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
    8 * 10 ^ 6 * D ^ 2 * Real.log q *
      ((k + Real.log ((L ^ D : ℕ) : ℝ)) * Real.log (2 * k) ^ ((D : ℝ)⁻¹) + Real.log (1 / ε)) ≤ s →
    IsRelativeDesign (circuitLaw q (brickwork L D (2 * D * s) σ).get) k ε

end StrongKDesign

end
