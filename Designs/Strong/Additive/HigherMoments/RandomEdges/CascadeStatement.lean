import Designs.Model.RandomEdgeStatement
import Results.Definitions.CoherentDesigns
import Results.Definitions.Laws

/-!
# Random edges: strong `k`-designs from parallel error in every sector, statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

## The model

Each of `T` gates is an independent Haar gate on `U(q²)` acting on an ordered pair of sites drawn from a probability
vector `w` (`iidLawW n q w T`). `AFwdLe μ k β` bounds the parallel error of every sector `U^{⊗p} ⊗ Ū^{⊗p'}` with
`p + p' ≤ k`, a half norm. `IsCoherentDesign ν k ε` is the definition of a design for adaptive experiments with `k` queries
to `U, Uᵀ, U†, Ū`, whose types may be chosen in superposition. There is no assumption on `w` beyond being a probability
vector. At least one gate is needed, because coherent queries detect a global phase.

## Main statements

* `RandomEdgeStrongOfParallel`: if `T` gates have parallel error at most `β` in every sector `p + p' ≤ k`, then every
  `T' ≥ 2 j T` (`j ≥ 1`, `T' ≥ 1`) gives a coherent `k`-design with error `(4k + 2) √((2β)^j)`.
* `RandomEdgeStrongTime`: if `T` gates have parallel error at most `1/4` in every sector `p + p' ≤ k`, then every
  `T' ≥ 2 max(1, ⌈2 log₂((4k + 2)/ε)⌉) T`, `T' ≥ 1`, gives a coherent `k`-design with error `ε`.

So the strong time is at most `2 max(1, ⌈2 log₂((4k + 2)/ε)⌉)` times the all-sector parallel time at error `1/4`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign randomEdgeLaw)

/-- **Strong error from parallel error, random edges.** If `T` gates drawn from `w` have parallel error at most `β`
in every sector `p + p' ≤ k`, then every `T' ≥ 2 j T` with `j ≥ 1` and `T' ≥ 1` gives a coherent `k`-design with error
`(4k + 2) √((2β)^j)`. -/
def RandomEdgeStrongOfParallel : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (T j T' : ℕ) (β : ℝ), 1 ≤ j → 1 ≤ T' → AFwdLe (iidLawW n q w T) k β → 2 * (j * T) ≤ T' →
      IsCoherentDesign (randomEdgeLaw q w T') k ((4 * k + 2) * √((2 * β) ^ j))

/-- **Strong time from all-sector parallel time, random edges.** If `T` gates drawn from `w` have parallel error at
most `1/4` in every sector `p + p' ≤ k`, then every `T' ≥ 2 max(1, ⌈2 log₂((4k + 2)/ε)⌉) T`, `T' ≥ 1`, gives a
coherent `k`-design with error `ε`. -/
def RandomEdgeStrongTime : Prop :=
  ∀ (n q k : ℕ) (w : Edge n → ℝ), (∀ e, 0 ≤ w e) → ∑ e, w e = 1 →
    ∀ (T T' : ℕ) (ε : ℝ), 0 < ε → 1 ≤ T' → AFwdLe (iidLawW n q w T) k (1 / 4) →
      2 * (max 1 ⌈2 * Real.logb 2 ((4 * k + 2) / ε)⌉₊ * T) ≤ T' →
      IsCoherentDesign (randomEdgeLaw q w T') k ε

end StrongKDesign

end
