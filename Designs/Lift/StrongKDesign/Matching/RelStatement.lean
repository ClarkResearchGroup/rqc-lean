import StrongKDesign.Matching.Statement
import StrongKDesign.RelErrorStatement
import StrongKDesign.StrongRelStatement

/-!
# Strong relative-error `k`-designs from independent random matchings: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Architectures/Matchings/Complete/MatchingRelDesign.lean`.

The circuit has `T` layers, each a uniformly random maximum matching of the complete graph on `n` sites with independent
Haar gates on `U(q²)`. Its law is `matchLaw n q T` (`Matching/Statement.lean`), so the error averages over the
matchings and the gates.

* `matchRate q = log (2 (q² + 1) / (q + 1)²)`. One layer brings the moment operator closer to Haar by at
  least the factor `exp (− matchRate q) = (q + 1)² / (2 (q² + 1))` in operator norm. For qubits this is `9/10`.
* `MatchingRelDesign`: `T ≥ (2 n k log q + log (1/ε)) / matchRate q` layers form a strong `k`-design with two-sided
  relative error `ε` (`StrongRelLe`, `StrongKDesign/RelErrorStatement.lean`). For qubits this is
  `13.2 n k + 9.5 log (1/ε)`.
* `MatchingRelDesignAdaptive`: after the same number of layers, every outcome of every adaptive experiment with at most
  `k` queries `U, Uᵀ, U†, Ū` has a probability within a factor `1 ± ε` of its Haar value.

The bounds hold for all `q ≥ 2`, `n ≥ 2`, `k` and `ε > 0`, and all constants are explicit.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The rate `log (2 (q² + 1) / (q + 1)²)` of one random matching layer. -/
def matchRate (q : ℕ) : ℝ := Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2)

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(2 n k log q + log (1/ε)) / matchRate q`. -/
def MatchingRelDesign : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) / matchRate q ≤ T → StrongRelLe (matchLaw n q T) k ε

/-- **Adaptive experiments**: after the same number of layers every outcome probability is within a factor `1 ± ε` of
its Haar value. -/
def MatchingRelDesignAdaptive : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) / matchRate q ≤ T → StrongRelProbLe (matchLaw n q T) k ε

end StrongKDesign

end
