import PathGap.Statement

/-!
# The spectral gap for local dimension at least three: statements

This file imports only Mathlib (through `PathGap/Statement.lean`) and is part of the audit surface. The proofs are in
`PathGap/Main.lean`. The definitions are those of `PathGap/Statement.lean`; `overlap q = q / (q² + 1)`. None of the
propositions below has an unproved hypothesis.

* `ThreeSiteTheorem`: for `q ≥ 3` the three-site bound holds at every order.
* `GapTheorem`: for `q ≥ 3`, `t ≥ 2` and `n ≥ 2` the largest `Δ` with `PathGapAt q t n Δ` is
  `1 − 2 overlap(q) cos (π / n)`. It does not depend on `t`.
* `PathGapTheorem`: for `q ≥ 3` and `k ≥ 2`, `pathGap q k = (q − 1)² / (q² + 1)`.
-/

noncomputable section

namespace PathGap

/-- For `q ≥ 3` the three-site bound holds at every order. -/
def ThreeSiteTheorem : Prop := ∀ q t : ℕ, 3 ≤ q → ThreeSiteBound q t

/-- For `q ≥ 3` the gap of the path Hamiltonian on `n ≥ 2` sites and `t ≥ 2` copies is
`1 − 2 overlap(q) cos (π / n)`. -/
def GapTheorem : Prop :=
  ∀ q t n : ℕ, 3 ≤ q → 2 ≤ t → 2 ≤ n →
    IsGreatest {Δ : ℝ | PathGapAt q t n Δ} (1 - 2 * overlap q * Real.cos (Real.pi / n))

/-- For `q ≥ 3` the path gap of every order `k ≥ 2` is `(q − 1)² / (q² + 1)`. -/
def PathGapTheorem : Prop :=
  ∀ q k : ℕ, 3 ≤ q → 2 ≤ k → pathGap q k = ((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)

end PathGap

end
