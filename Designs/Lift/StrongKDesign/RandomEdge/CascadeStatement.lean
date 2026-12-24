import StrongKDesign.RandomEdge.WeakStatement

/-!
# Random edges: strong `k`-designs from parallel error in every sector, statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

Each of `T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of sites drawn from a probability
vector `w` (`iidLawW n q w T`). `AFwdLe μ k β` bounds the parallel error of every sector `U^{⊗p} ⊗ Ū^{⊗p'}` with
`p + p' ≤ k`; `SErrLe μ k ε` bounds the strong error against adaptive experiments with at most `k` queries to
`U, Uᵀ, U†, Ū`. Both are half norms. There is no assumption on `w` beyond being a probability vector, and none on
`pathGap`.

## Main statements

* `RandomEdgeStrongOfParallel`: if `T` gates have parallel error at most `β` in every sector `p + p' ≤ k`, then every
  `T' ≥ 2 j T` (`j ≥ 1`) has strong `k`-error at most `(4k + 2) √((2β)^j)`.
* `RandomEdgeStrongTime`: if `T` gates have parallel error at most `1/4` in every sector `p + p' ≤ k`, then every
  `T' ≥ 2 max(1, ⌈2 log₂((4k + 2)/ε)⌉) T` has strong `k`-error at most `ε`.

So the strong time is at most `2 max(1, ⌈2 log₂((4k + 2)/ε)⌉)` times the all-sector parallel time at error `1/4`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong error from parallel error, random edges.** If `T` gates drawn from `w` have parallel error at most `β`
in every sector `p + p' ≤ k`, then every `T' ≥ 2 j T` with `j ≥ 1` has strong `k`-error at most
`(4k + 2) √((2β)^j)`. -/
def RandomEdgeStrongOfParallel : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (T j T' : ℕ) (β : ℝ), 1 ≤ j → AFwdLe (iidLawW n q w T) k β → 2 * (j * T) ≤ T' →
      SErrLe (iidLawW n q w T') k ((4 * k + 2) * √((2 * β) ^ j))

/-- **Strong time from all-sector parallel time, random edges.** If `T` gates drawn from `w` have parallel error at
most `1/4` in every sector `p + p' ≤ k`, then every `T' ≥ 2 max(1, ⌈2 log₂((4k + 2)/ε)⌉) T` has strong `k`-error at
most `ε`. -/
def RandomEdgeStrongTime : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (T T' : ℕ) (ε : ℝ), 0 < ε → AFwdLe (iidLawW n q w T) k (1 / 4) →
      2 * (max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / ε)⌉₊ * T) ≤ T' →
      SErrLe (iidLawW n q w T') k ε

end StrongKDesign

end
