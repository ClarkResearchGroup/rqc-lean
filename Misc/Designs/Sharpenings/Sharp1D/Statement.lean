import Results.Definitions.Laws
import Results.Strong.Relative

/-!
# One-dimensional brickwork, weak relative error, every `k`: statement

This file imports only Mathlib (through the Statement files it imports).

`BrickworkWeakRelSharp`: brickwork on an open chain of `n` sites is a weak `k`-design with relative error `ε` in depth
`log (n/ε) / log ((q² + 1)/(2 q))`, up to a term of order `log log (n/ε)` and a term that depends only on `k` and `q`.
The coefficient of `log (n/ε)` is the same for every `k`. For `k ≥ 2` it cannot be improved, because a `k`-design is a
2-design: the lower bound for brickwork on an even number of sites, `BlockEquilibration.BrickworkDepthLower` in `Misc/`,
has the same one as `n → ∞`. The other two constants are far from optimal.
-/

noncomputable section

namespace StrongKDesign

open Real
open ApproxDesign (IsRelativeDesign circuitLaw)

/-- **Weak relative-error `k`-designs from one-dimensional brickwork, with the sharp rate.** `T` layers of brickwork on
`n ≥ 2` sites with independent Haar gates on `U(q²)`, `q ≥ 2`, form a weak `k`-design with relative error `ε ≤ 1` if
`T ≥ log (n/ε) / log ((q² + 1)/(2 q)) + 160 log (1 + log (n/ε)) + 10⁹ (k log (2 k) log q)²`. -/
def BrickworkWeakRelSharp : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    log (n / ε) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 160 * log (1 + log (n / ε)) +
        10 ^ 9 * (k * log (2 * k) * log q) ^ 2 ≤ T →
      IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε

end StrongKDesign

end
