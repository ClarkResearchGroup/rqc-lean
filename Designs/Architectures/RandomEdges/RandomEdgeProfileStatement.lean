import StrongDesign.RandomEdge.StrongStatement

/-!
# Statement: strong 2-designs from i.i.d. edges, in terms of the edge-isoperimetric profile

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface. The
proofs are in `StrongDesign/ProofRandomEdgeProfile.lean`; the paper proof is in
`Notes/12_12_random_edge_profile_bound.tex`.

Each of the `T` gates is Haar-random on an independent edge drawn
from `w`. Let `φ(s)` be a lower bound on the boundary weight `w(∂A) = cutW w A` of every set `A` of `s` sites
(`1 ≤ s ≤ n − 1`; the best choice is the edge-isoperimetric profile `min_{|A| = s} w(∂A)`), and let `0 < c ≤ φ(s)`
for these `s` (the best choice is the minimum cut). With `S = ∑_{s=1}^{n−1} 1/φ(s)` (`profSum`) and
`A_q = 2 (q² + 1)/(q² − 2)` (`profA`; `A_2 = 5`, `A_3 = 20/7`):

* `ProfileAbar`: the annealed voter started at one site is not absorbed after `T` steps with probability at most
  `exp(c S) (1 − c/A_q)^T`.
* `StrongDesignRandomEdgeProfile`: `T ≥ A_q (S + log(n/ε)/c)` (mixed types) and `T ≥ randSameTimeCut n q c ε`
  (same types) give advantage `≤ ε` for every two-query experiment.

There is no hypothesis on a graph, its degree, diameter or volume: the graph enters only through `φ`. For uniform
edges, `S = (n − 1) H_{n−1}` and `c = 2/n` on the complete graph, and `S ≤ 2 D² n^{1 + 1/D}`, `c ≥ 1/n` on the
`D`-dimensional grid (these evaluations are not formalized). The logarithm is additive; Corollary R3 of
`note/random_edges.md` has `2 S ⌈log₂(n/ε)⌉/(2p − 1)`.
-/

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-- `A_q = 2 (q² + 1)/(q² − 2)`. -/
def profA (q : ℕ) : ℝ := 2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 2)

/-- `S = ∑_{s=1}^{n−1} 1/φ(s)`. -/
def profSum (n : ℕ) (φ : ℕ → ℝ) : ℝ := ∑ s ∈ Finset.Ico 1 n, (φ s)⁻¹

/-- Profile bound for the annealed voter: if `c ≤ φ(s)` for `1 ≤ s ≤ n − 1` and `φ(|A|) ≤ w(∂A)` for every
non-absorbed `A`, then `ᾱ_y(T) ≤ exp(c S) (1 − c/A_q)^T`. -/
def ProfileAbar : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (φ : ℕ → ℝ) (c : ℝ), 2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < c →
    (∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s) → (∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) →
    ∀ (T : ℕ) (y : Fin n), abarFrom q w T {y} ≤ Real.exp (c * profSum n φ) * (1 - c / profA q) ^ T

/-- Strong 2-design from i.i.d. edges in terms of a profile bound `φ` with `c ≤ φ`: `T ≥ A_q (S + log(n/ε)/c)` and
`T ≥ randSameTimeCut n q c ε` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignRandomEdgeProfile : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (φ : ℕ → ℝ) (c ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < c →
    (∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s) → (∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    profA q * (profSum n φ + Real.log (n / ε) / c) ≤ T →
    randSameTimeCut n q c ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign

end
