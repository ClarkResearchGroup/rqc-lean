import Designs.Model.WeakStatement
import Results.Strong.Relative

/-!
# One-dimensional brickwork, additive error for parallel queries, every `k`: statement

`BrickworkWeakParallel`: against experiments that make their `k` queries to `U` in parallel (`WeakErrLe`, half the
diamond norm), one-dimensional brickwork has error `ε` in depth `(log n / 2 + log (1/ε)) / log ((q² + 1)/(2 q))`, up to
a term of order `log log (n/ε)` and a term that depends only on `k` and `q`. For relative error the coefficient of
`log n` is twice as large, and that is the best possible one (`BrickworkWeakRelSharp` in
`Misc/Designs/Sharpenings/Sharp1D/Statement.lean`). `ApproxDesign.IsWeakDesign` also allows adaptive experiments, so the
statement does not give it.
-/

noncomputable section

namespace StrongKDesign

open Real

/-- **Weak `k`-designs from one-dimensional brickwork, additive error for parallel queries.** `T` layers of brickwork
on `n ≥ 2` sites with independent Haar gates on `U(q²)`, `q ≥ 2`, are within `ε ≤ 1` of Haar measure in half the diamond
norm of the `p`-copy channels, for all `p ≤ k`, if
`T ≥ (log n / 2 + log (1/ε)) / log ((q² + 1)/(2 q)) + 80 log (1 + log (n/ε)) + 10⁹ (k log (2 k) log q)²`. -/
def BrickworkWeakParallel : Prop :=
  ∀ (n q k s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
    (log n / 2 + log (1 / ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 80 * log (1 + log (n / ε)) +
        10 ^ 9 * (k * log (2 * k) * log q) ^ 2 ≤ T →
      WeakErrLe (lawAvg (q := q) (chainBrickwork n s T).get) k ε

end StrongKDesign

end
