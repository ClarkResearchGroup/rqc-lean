import StrongDesign.RandomEdge.StrongStatement

/-!
# Statement: strong 2-designs from i.i.d. edges via a hitting time

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface. The
proof is in `StrongDesign/RandomEdge/Hit.lean`.

Each of the `T` gates is Haar-random on an independent edge drawn from `w`. The hitting hypothesis concerns two sites at
a time: the annealed voter started at any site `y` contains any other site `x` after `τ` steps with probability at least
`c`. The fill hypothesis of `StrongDesignRandomEdgeFill` (`RandomEdge/FillStatement.lean`) asks for all sites at once,
so it implies this one. There is no hypothesis on cuts: the hitting hypothesis forces every cut to have weight at least
`c/τ`.

## Main statement

* `StrongDesignRandomEdgeHit`: with the hitting hypothesis, `T ≥ randSameTimeCut n q (c/τ) ε` gives advantage `≤ ε`
  for every two-query experiment, of any query types.
-/

open Finset

noncomputable section

namespace StrongDesign

/-- Strong 2-design from i.i.d. edges in terms of a hitting time `τ`: if the annealed voter started at any site `y`
contains any other site `x` after `τ` steps with probability at least `c`, then
`T ≥ randSameTimeCut n q (c/τ) ε = 2 ((q + 1)/(q − 1))² τ log(35 n/ε) / c` gives advantage `≤ ε` for every two-query
experiment. -/
def StrongDesignRandomEdgeHit : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (c ε : ℝ) (τ : ℕ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < c →
    (∀ x y : Fin n, x ≠ y → c ≤ ∑ D with x ∈ D, (annVoter q w ^ τ) {y} D) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ,
    randSameTimeCut n q (c / τ) ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign

end
