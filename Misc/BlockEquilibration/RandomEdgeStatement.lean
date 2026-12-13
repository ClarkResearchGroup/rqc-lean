import BlockEquilibration.RandomEdge.Statement

/-!
# Relative error when edges are sampled i.i.d.: qubit statement

Imports only Mathlib (through `BlockEquilibration.RandomEdgeStatement`). It holds the part of
`SecondMoment/BlockEquilibration/RandomEdgeStatement.lean` that was superseded: the qubit form of Theorem R in depth
form has explicit constants only and is the case `q = 2` of `TheoremRDepth`. The proof is in
`Misc/BlockEquilibration/RandomEdge/Depth.lean`.

## Main statements

* `TheoremRQubit`: `q = 2`, `T ≥ (18/c_G) log(17.2 n/ε)` gives relative error `≤ ε`.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- Theorem R for qubits: `T ≥ (18/c_G) log(17.2 n/ε)` gives relative error at most `ε` (uniform
sampling of the edges of `G`: `c_G = mincut/|E|`). -/
def TheoremRQubit : Prop :=
  ∀ (n : ℕ) (w : Gate n → ℝ) (cG ε : ℝ), 2 ≤ n → IsCutBound w cG → 0 < cG →
    0 < ε → ε ≤ 1 → ∀ T : ℕ, 18 / cG * Real.log (17.2 * n / ε) ≤ T →
    ∀ σ τ : Config n, parity σ = parity τ →
      |(avgKernel 2 w ^ T) σ τ / sectorWeight 2 τ - 1| ≤ ε

end BlockEquilibration
