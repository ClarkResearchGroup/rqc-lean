import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement

/-!
# Uniformly random pairs, `k = 2`, relative error: the sharp gate count (statement)

This file imports only Mathlib (through the Statement files of `Designs` and `Results`). It improves the gate count of
`RelativeDesignAllToAll` (`Designs/Weak/Relative/SecondMoments/ArchitecturesStatement.lean`), which is
`10 n log (16 q n²/ε)`, to its true leading term.

## Main statement

* `RelativeDesignPairsSharp`: `c n log (n/ε)` gates, for every `c > (q² + 1)/(2 (q² - 1))` and `n ≥ n₀(q, c)`. For
  qubits every `c > 5/6` is enough.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign (unifW)

/-- **Uniformly random pairs of sites.** For every `c > (q² + 1)/(2 (q² - 1))`, that is, `c > 5/6` for qubits, and
`n ≥ n₀(q, c)` sites, `T ≥ c n log (n/ε)` independent gates on uniformly random pairs form a weak 2-design with relative
error `ε ≤ 1`. The constant is the best possible one: by `RelativeDesignPairsLowerCount`
(`Results/LowerBounds/WeakRelativeError.lean`), such a design needs at least
`(1 - o(1)) (q² + 1)/(2 (q² - 1)) n log (n/ε)` gates if `ρ^n ≤ ε ≤ 1`, where `ρ² = 1 - ((q - 1)/(q + 1))⁴`. -/
def RelativeDesignPairsSharp : Prop :=
  ∀ (q : ℕ) [NeZero q] (c : ℝ), 2 ≤ q → ((q : ℝ) ^ 2 + 1) / (2 * ((q : ℝ) ^ 2 - 1)) < c →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (ε : ℝ) (T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
      0 < ε → ε ≤ 1 → c * n * Real.log (n / ε) ≤ T →
      ApproxDesign.IsRelativeDesign (ApproxDesign.scheduleLaw q (randomEdges (unifW n) h0 h1 T)) 2 ε

end StrongDesign

end
