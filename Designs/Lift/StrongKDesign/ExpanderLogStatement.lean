import StrongKDesign.Rows.Statement
import StrongKDesign.Middle.PathGap
import StrongKDesign.Expander.WinStatement

/-!
# Strong `k`-designs in single-logarithmic depth on expanders and on the complete graph: statements

Note: "Strong unitary designs on expanders and the complete graph" (4 Dec 2026), Theorem 1.1 for `k ≥ 3`; plan
`Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. This file imports only Mathlib (through the Statement files
`StrongKDesign/Rows/Statement.lean`, `StrongKDesign/Middle/PathGap.lean`, `StrongKDesign/Expander/WinStatement.lean`
and those they import). The proofs are in `StrongKDesign/ExpanderLogProof.lean`.

A schedule is a list of *matching layers* of a graph `G`: each layer is a list of edges of `G`, no two of which share
a site, so the depth of the schedule is the number of layers. Every gate is an independent Haar gate on `U(q²)`.
Errors are in the half norm (`SErrLe`, fixed-word adaptive tests with queries `U, Ū, Uᵀ, U†`).

The construction alternates `k − 1` strong 2-design seeds with `k − 2` *block middles*: two layers of disjoint
blocks of about `log_q(n/θ²)` sites, each block running sweeps of a spanning tree of the block, which approximate the
Haar twirl on the block; the block twirls are glued in CP order. The only non-arithmetic assumptions are
`0 < pathGap q k` (`StrongKDesign/Middle/PathGap.lean`) and, on expanders, Win's spanning-tree criterion
`WinSpanningTree` (`StrongKDesign/Expander/WinStatement.lean`), a published theorem of graph theory not proved in
Lean.

## Constants

With `θ = kTheta 136 ε k = 68 (ε/136)^(2^(k−3))`:
* `elV n k θ = θ² / (128 k⁴ n)` — accuracy of the seeds; `elEll n q k θ = max 2 ⌈log_q (1/elV)⌉₊` — tile length `ℓ`;
* `elSweeps n q k b g Δ θ = ⌈(3 k b ln q + 2 ln(4 (k + 1) n / θ)) / ln(1 + Δ²/(2g²))⌉₊` — sweeps per block of at
  most `b` sites whose spanning sweep has overlap `g`;
* expanders (max degree `D ≥ 2`, edge expansion `h`): `expR D h = 2 + ⌈D(D + 1)/h⌉₊`, blocks of at most
  `(expR + 1)(D + 1) ℓ` sites, `2D − 1` layers per sweep, seeds of `⌈expanderR₂ n q (h/(2(2D − 1))) elV⌉₊` windows of
  `2D − 1` layers;
* `K_n`: blocks of at most `3ℓ` sites on a Hamiltonian path, 2 layers per sweep, seeds of `knSeedDepth n q elV`
  layers (random perfect matchings, fixed by averaging, and path brickwork).

Since `ln(1/elV) = 2^(k−2) ln(136/ε) + ln(128 k⁴ n) − ln 4624`, both depths are `C · (2^(k−2) ln(136/ε) + ln n)`:
one logarithm in `n` and in `1/ε`.

## Main statements

* `ExpanderKDesignLogGap`: on a connected graph with max degree `≤ D` and edge expansion `≥ h`, there is a schedule
  of `≤ expDepth` matching layers with strong `k`-error `≤ ε`.
* `CompleteKDesignLogGap`: on `K_n` (every pair of sites is an edge), a schedule of `≤ knDepth` matching layers.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- A matching layer of `G`: edges of `G`, pairwise without a common site. -/
def IsMatchingLayer (G : SimpleGraph (Fin n)) (l : List (Edge n)) : Prop :=
  (∀ e ∈ l, G.Adj e.1.1 e.1.2) ∧ l.Pairwise fun e f => ¬ Touches e f

/-- Every vertex of `G` has at most `D` neighbours. -/
def MaxDegLe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter fun w => G.Adj v w).card ≤ D

/-- Edge expansion at least `h`: every set `A` with `0 < |A| ≤ n/2` has at least `h|A|` edges leaving it. -/
def EdgeExpansionGe (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) : Prop :=
  ∀ A : Finset (Fin n), 0 < A.card → 2 * A.card ≤ n →
    h * A.card ≤ ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card

/-- Seed accuracy `θ² / (128 k⁴ n)`. -/
def elV (n k : ℕ) (θ : ℝ) : ℝ := θ ^ 2 / (128 * (k : ℝ) ^ 4 * n)

/-- Tile length `ℓ = max 2 ⌈log_q (1/elV)⌉₊`. -/
def elEll (n q k : ℕ) (θ : ℝ) : ℕ := max 2 ⌈Real.logb q (1 / elV n k θ)⌉₊

/-- Sweeps per block of at most `b` sites with overlap `g`. -/
def elSweeps (n q k b g : ℕ) (Δ θ : ℝ) : ℕ :=
  ⌈(3 * (k : ℝ) * b * Real.log q + 2 * Real.log (4 * ((k : ℝ) + 1) * n / θ)) /
    Real.log (1 + Δ ^ 2 / (2 * (g : ℝ) ^ 2))⌉₊

/-- Degree bound of the tile tree on an expander: `2 + ⌈D(D + 1)/h⌉₊`. -/
def expR (D : ℕ) (h : ℝ) : ℕ := 2 + ⌈(D : ℝ) * (D + 1) / h⌉₊

/-- Depth on an expander: `(k − 1)` seeds and `(k − 2)` block middles. -/
def expDepth (n q k D : ℕ) (h Δ ε : ℝ) : ℕ :=
  (k - 1) * ((2 * D - 1) * ⌈expanderR₂ n q (h / (2 * (2 * (D : ℝ) - 1))) (elV n k (kTheta 136 ε k))⌉₊) +
    (k - 2) * (2 * (2 * D - 1) *
      elSweeps n q k ((expR D h + 1) * (D + 1) * elEll n q k (kTheta 136 ε k)) (2 * D - 2) Δ (kTheta 136 ε k))

/-- Matching layers of the random-matching part of a `K_n` seed: `⌈4 (1 + m₀)/c · ln(n³/u)⌉₊`. -/
def knMatchLayers (n q : ℕ) (u : ℝ) : ℕ := ⌈4 * (1 + m0U q 1) / cU q 1 * Real.log ((n : ℝ) ^ 3 / u)⌉₊

/-- Depth of a `K_n` seed: two blocks of random perfect matchings and `⌈sameTypeCount⌉₊` path brickwork windows. -/
def knSeedDepth (n q : ℕ) (u : ℝ) : ℕ := 2 * knMatchLayers n q u + 2 * ⌈sameTypeCount n q u⌉₊

/-- Depth on `K_n`. -/
def knDepth (n q k : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * knSeedDepth n q (elV n k (kTheta 136 ε k)) +
    (k - 2) * (2 * 2 * elSweeps n q k (3 * elEll n q k (kTheta 136 ε k)) 2 Δ (kTheta 136 ε k))

/-- **Theorem 1.1 on expanders, `k ≥ 3`, given the path gap and Win's criterion.** On a connected graph `G` with
maximum degree `≤ D` (`D ≥ 2`) and edge expansion `≥ h > 0`, there is a schedule of at most `expDepth` matching layers
of `G` with strong `k`-error `≤ ε`. -/
def ExpanderKDesignLogGap : Prop :=
  WinSpanningTree →
  ∀ (n q k D : ℕ) (h ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 ≤ n → 2 ≤ q → 3 ≤ k → 2 ≤ D → 0 < h → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    G.Connected → MaxDegLe G D → EdgeExpansionGe G h →
    ∃ layers : List (List (Edge n)), (∀ l ∈ layers, IsMatchingLayer G l) ∧
      layers.length ≤ expDepth n q k D h (pathGap q k) ε ∧
      SErrLe (lawAvg (q := q) (layers.flatten).get) k ε

/-- **Theorem 1.1 on the complete graph, `k ≥ 3`, given the path gap.** On `K_n` there is a schedule of at most
`knDepth` matching layers with strong `k`-error `≤ ε`. -/
def CompleteKDesignLogGap : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 → 0 < pathGap q k →
    ∃ layers : List (List (Edge n)), (∀ l ∈ layers, IsMatchingLayer ⊤ l) ∧
      layers.length ≤ knDepth n q k (pathGap q k) ε ∧
      SErrLe (lawAvg (q := q) (layers.flatten).get) k ε

end StrongKDesign
