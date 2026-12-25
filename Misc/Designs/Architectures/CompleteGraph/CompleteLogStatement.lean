import Misc.Designs.Architectures.Expander.ExpanderLogStatement
import Misc.Designs.StrongKDesign.LadderStatement

/-!
# Strong `k`-designs in single-logarithmic depth on the complete graph: statement

Note: "Strong unitary designs on expanders and the complete graph" (4 Dec 2026), Theorem 1.1 for `k ≥ 3` on `K_n`;
plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`. This file imports only Mathlib (through the Statement file
`Misc/Designs/Architectures/Expander/ExpanderLogStatement.lean`, which defines the matching layers `IsMatchingLayer` and
the constants `elV`, `elEll`, `elSweeps`, and those it imports). The proof is in
`Misc/Designs/Architectures/CompleteGraph/CompleteLogProof.lean`.

## Constants

With `θ = kTheta 136 ε k`: blocks of at most `3ℓ` sites (`ℓ = elEll n q k θ`) on a Hamiltonian path, 2 layers per
sweep, seeds of `knSeedDepth n q elV` layers (random perfect matchings, fixed by averaging, and path brickwork). The
depth `knDepth` is `C · (2^(k−2) ln(136/ε) + ln n)`.

## Main statements

* `CompleteKDesignLogGap`: on `K_n` (every pair of sites is an edge), a schedule of `≤ knDepth` matching layers
  with strong `k`-error `≤ ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- Matching layers of the random-matching part of a `K_n` seed: `⌈4 (1 + m₀)/c · ln(n³/u)⌉₊`. -/
def knMatchLayers (n q : ℕ) (u : ℝ) : ℕ := ⌈4 * (1 + m0U q 1) / cU q 1 * Real.log ((n : ℝ) ^ 3 / u)⌉₊

/-- Depth of a `K_n` seed: two blocks of random perfect matchings and `⌈sameTypeCount⌉₊` path brickwork windows. -/
def knSeedDepth (n q : ℕ) (u : ℝ) : ℕ := 2 * knMatchLayers n q u + 2 * ⌈sameTypeCount n q u⌉₊

/-- Depth on `K_n`. -/
def knDepth (n q k : ℕ) (Δ ε : ℝ) : ℕ :=
  (k - 1) * knSeedDepth n q (elV n k (kTheta 136 ε k)) +
    (k - 2) * (2 * 2 * elSweeps n q k (3 * elEll n q k (kTheta 136 ε k)) 2 Δ (kTheta 136 ε k))

/-- **Theorem 1.1 on the complete graph, `k ≥ 3`.** On `K_n` there is a schedule of at most
`knDepth` matching layers with strong `k`-error `≤ ε`. -/
def CompleteKDesignLogGap : Prop :=
  ∀ (n q k : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 3 ≤ k → 0 < ε → ε ≤ 1 →
    ∃ layers : List (List (Edge n)), (∀ l ∈ layers, IsMatchingLayer ⊤ l) ∧
      layers.length ≤ knDepth n q k (pathGap q k) ε ∧
      SErrLe (lawAvg (q := q) (layers.flatten).get) k ε

end StrongKDesign
