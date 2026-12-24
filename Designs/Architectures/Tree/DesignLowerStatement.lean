import Architectures.Tree.GraphStatement

/-!
# Statement: design lower bound for random edges of the complete `d`-ary tree

This file imports only Mathlib (through `Architectures/Tree/GraphStatement.lean`) and is an audit surface.

* `TreeDesignLower`: on the complete `d`-ary tree of height `H` with `d ≥ 8 q⁴`, take `T` Haar gates on independent
  uniformly random tree edges. Let `1 ≤ m` and `ℓ(ℓ+1)/2 + m ≤ H`. If `T ≤ 2^ℓ ⌊(n - 1)/(2 p q²)⌋`, where
  `p = q²/(q²+1)`, then for each mixed pair of query types some two-query experiment has advantage at least
  `1 - 2 q^(-2m)`. Proved in `Architectures/Tree/DesignLower.lean`.
-/

namespace StrongDesign

/-- Random edges on the complete `d`-ary tree with `d ≥ 8 q⁴`: after at most `2^ℓ ⌊(n-1)/(2 p q²)⌋` gates, where
`ℓ(ℓ+1)/2 + m ≤ H`, each mixed pair of query types has a two-query experiment with advantage at least
`1 - 2 / q^(2m)`. -/
def TreeDesignLower : Prop :=
  ∀ (n q d H : ℕ) [NeZero q] (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ),
    IsDaryTree d H root par ht → 2 ≤ q → 8 * q ^ 4 ≤ d →
    ∀ (ℓ m : ℕ), 1 ≤ m → ℓ * (ℓ + 1) / 2 + m ≤ H →
    ∀ T : ℕ, T ≤ 2 ^ ℓ * ⌊((n : ℝ) - 1) / (2 * coefP q * (q : ℝ) ^ 2)⌋₊ →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward →
      ∃ x : Experiment n q (Reg n q),
        1 - 2 / (q : ℝ) ^ (2 * m) ≤ annAdvantage (q := q) (treeW root par) T Q₁ Q₂ x

end StrongDesign
