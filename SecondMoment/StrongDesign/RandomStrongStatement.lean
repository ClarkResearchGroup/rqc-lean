import StrongDesign.RandomEdgeStatement

/-!
# Strong 2-designs from gates on independently sampled edges: statement

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface.

Model (`RandomEdgeStatement.lean`): `w` is a probability vector on ordered pairs of distinct sites; gate `t` is Haar
on `U(q²)` and acts on an independent pair `e_t ∼ w`; `annAdvantage w T` is the advantage of an experiment against
this ensemble of `T` gates, averaged over the pairs. `ĉ` is a sparsest-cut constant of `w`:
`w(∂A) ≥ ĉ |A| (n − |A|)` for every nonempty proper `A`.

Two thresholds, one per type of experiment:

* `randMixedTime n q ĉ ε = ((3q² + 1)/(q² − 1))² (3 log n + log(1/ε)) / (ĉ n)`, mixed types (one forward query and
  one backward query; Theorem U at `λ = 1`, `theoremUSparsestTau`, with its constants bounded in closed form);
* `randSameTime n q ĉ ε = 2 ((q + 1)/(q − 1))² log(35 n/ε) / (ĉ (n − 1))`, same types (Theorem R of
  `BlockEquilibration` with `c_G = ĉ (n − 1)`, plus the weight of the schedules that leave some site untouched).

## Main statement

* `StrongDesignRandomEdge`: `T ≥ randMixedTime` and `T ≥ randSameTime` give advantage `≤ ε` for every two-query
  experiment, of any query types.

For qubits on the complete graph with uniform pairs (`ĉ = 2/(n(n − 1))`) the thresholds are about
`9.4 (n − 1)(3 log n + log(1/ε))` and `9 n log(35 n/ε)` gates.
-/

open Real

noncomputable section

namespace StrongDesign

/-- Mixed-type threshold: `((3q² + 1)/(q² − 1))² (3 log n + log(1/ε)) / (ĉ n)`. -/
def randMixedTime (n q : ℕ) (chat ε : ℝ) : ℝ :=
  ((3 * (q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1)) ^ 2 * (3 * Real.log n + Real.log (1 / ε)) / (chat * n)

/-- Same-type threshold: `2 ((q + 1)/(q − 1))² log(35 n/ε) / (ĉ (n − 1))`. -/
def randSameTime (n q : ℕ) (chat ε : ℝ) : ℝ :=
  2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * Real.log (35 * n / ε) / (chat * ((n : ℝ) - 1))

/-- Strong 2-design from i.i.d. edges: with sparsest-cut constant `ĉ > 0`, `T ≥ randMixedTime` and
`T ≥ randSameTime` give advantage `≤ ε` for every two-query experiment. -/
def StrongDesignRandomEdge : Prop :=
  ∀ (n q : ℕ) [NeZero q] (w : Edge n → ℝ) (chat ε : ℝ),
    2 ≤ q → 2 ≤ n → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 < chat →
    (∀ A : Finset (Fin n), ¬ Absorbed A → chat * (A.card * (n - A.card : ℝ)) ≤ cutW w A) →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, randMixedTime n q chat ε ≤ T → randSameTime n q chat ε ≤ T →
    ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε

end StrongDesign
