import Designs.ApproxDesign.ScheduleLawStatement
import Designs.ApproxDesign.VariantStatement
import Designs.Model.MatchingStatement

/-!
# Strong relative-error `k`-designs from independent random matchings: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface. The proofs are
in `Designs/Strong/Relative/MatchingDesign.lean`.

The circuit has `T` layers, each a uniformly random maximum matching of the complete graph on `n` sites with independent
Haar gates on `U(q²)`. Its law is `scheduleLaw q (matchingSchedule n T)`, so the error averages over the
matchings and the gates.

* `matchRate q = log (2 (q² + 1) / (q + 1)²)`. One layer brings the moment operator closer to Haar by at
  least the factor `exp (− matchRate q) = (q + 1)² / (2 (q² + 1))` in operator norm. For qubits this is `9/10`.
* `MatchingRelDesign`: `T ≥ (2 n k log q + log (1/ε)) / matchRate q` layers form a strong `k`-design with
  relative error `ε` (`ApproxDesign.IsStrongRelativeDesign`): every outcome of every adaptive experiment with `k` queries,
  each to `U, Uᵀ, U†` or `Ū`, has a probability within a factor `1 ± ε` of its Haar value. For qubits this is
  `13.2 n k + 9.5 log (1/ε)`.

The bounds hold for all `q ≥ 2`, `n ≥ 2`, `k` and `ε > 0`, and all constants are explicit.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongRelativeDesign scheduleLaw)

/-- The rate `log (2 (q² + 1) / (q + 1)²)` of one random matching layer. -/
def matchRate (q : ℕ) : ℝ := Real.log (2 * ((q : ℝ) ^ 2 + 1) / ((q : ℝ) + 1) ^ 2)

/-- **Strong relative-error `k`-designs from independent random matchings** in depth
`(2 n k log q + log (1/ε)) / matchRate q`. -/
def MatchingRelDesign : Prop :=
  ∀ (q k n : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε →
    ∀ T : ℕ, (2 * n * k * Real.log q + Real.log (1 / ε)) / matchRate q ≤ T →
      IsStrongRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε

end StrongKDesign

end
