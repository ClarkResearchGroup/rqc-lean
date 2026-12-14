import Architectures.RandomEdges.TreeGraphStatement

/-!
# Statement: lower bound for the voter chain on the complete `d`-ary tree

This file imports only Mathlib (through `Architectures/RandomEdges/TreeGraphStatement.lean`) and is an audit
surface. Paper: `Notes/13_12_crossing_lower_bound.tex`, Theorem 7.

* `TreeVoterLower`: on the complete `d`-ary tree with `d ≥ 8 q⁴`, the annealed voter chain `annVoter q (treeW root par)`
  started at `{root}` has not reached a given site at depth `m ≥ 1` within `2^ℓ ⌊(n - 1)/(2 p q²)⌋` gates, except with
  probability `(2q²/d)(2q²/(d+2))^(m-1)`, provided `H ≥ ℓ(ℓ+1)/2 + m`. Proved in `Architectures/RandomEdges/TreeLower.lean`.
-/

namespace StrongDesign

/-- On the complete `d`-ary tree with `d ≥ 8 q⁴`, the voter chain started at the root has not reached a site at
depth `m` within `2^ℓ ⌊(n-1)/(2 p q²)⌋` gates, except with probability `(2q²/d)(2q²/(d+2))^(m-1)`, provided
`H ≥ ℓ(ℓ+1)/2 + m`. -/
def TreeVoterLower : Prop :=
  ∀ (n q d H : ℕ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 8 * q ^ 4 ≤ d →
    ∀ (ℓ m : ℕ) (x : Fin n), 1 ≤ m → ℓ * (ℓ + 1) / 2 + m ≤ H → ht x + m = H →
    ∀ T : ℕ, T ≤ 2 ^ ℓ * ⌊((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)⌋₊ →
      ∑ D ∈ Finset.univ.filter (fun D : Finset (Fin n) => x ∈ D), (annVoter q (treeW root par) ^ T) {root} D
        ≤ 2 * (q : ℝ) ^ 2 / d * (2 * (q : ℝ) ^ 2 / (d + 2)) ^ (m - 1)

end StrongDesign
