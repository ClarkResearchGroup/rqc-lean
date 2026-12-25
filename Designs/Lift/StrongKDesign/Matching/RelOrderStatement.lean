import StrongKDesign.Matching.RelStatement

/-!
# The order of the strong relative-error depth of random matchings: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proof is
in `Architectures/Matchings/Complete/MatchingRelOrder.lean`.

`MatchingRelOrder` bounds the depth from both sides. For fixed `q`, `k` and `ε` both bounds are linear in `n`, and the
lower one does not depend on `k ≥ 2`. The depth therefore has the same order in `n` for every constant `k ≥ 2`.
-/

noncomputable section

namespace StrongKDesign

/-- **Linear depth from both sides.** For `k ≥ 2` and `0 < ε ≤ 1`, `T` independent random matching layers form a strong
`k`-design with (two-sided) relative error `ε` only if `T ≥ n / 2`, and always if
`T ≥ (2 n k log q + log (1/ε)) / matchRate q`. -/
def MatchingRelOrder : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
    (∀ T : ℕ, StrongRelLe (matchAvgC n q T) k ε → (n : ℝ) / 2 ≤ T) ∧
      ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) / matchRate q ≤ T → StrongRelLe (matchAvgC n q T) k ε

end StrongKDesign

end
