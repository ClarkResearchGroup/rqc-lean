import StrongKDesign.Defs
import StrongKDesign.Matching.Statement

/-!
# Strong `k`-designs from independent random matchings: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`matchLaw n q T` is the law of the circuit on `n` sites of local dimension `q` made of `T` layers, each a uniformly
random maximum matching of the complete graph with independent Haar gates on `U(q²)` (`Matching/Statement.lean`).
`SErrLe μ k ε` is strong `k`-design error at most `ε` (all queries `U, Uᵀ, U†, Ū`, adaptive, half trace norm).

## Statements

* `MatchingDesign`: for all `q ≥ 2` there is `C` such that for all `k ≥ 2`, `n ≥ 2`, `0 < ε ≤ 1`, every `T ≥ C k log(2k) log(2nk/ε)` layers give a strong `k`-design with error `ε`. The constant
  does not depend on `k`, `n` or `ε`.
* `MatchingDesignGap`: the same with a constant `C` that may depend on `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong `k`-designs from independent random matchings** in depth `O(k log(2k) log(nk/ε))`. -/
def MatchingDesign : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ), 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T → SErrLe (matchLaw n q T) k ε

/-- **The same with a constant that may depend on `k`.** -/
def MatchingDesignGap : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 →
      ∀ T : ℕ, C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ T → SErrLe (matchLaw n q T) k ε

end StrongKDesign

end
