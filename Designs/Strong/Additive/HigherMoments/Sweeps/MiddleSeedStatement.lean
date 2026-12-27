import Designs.Model.SweepStatement
import Results.Constants

/-!
# Consecutive sweeps of a connected graph after a seed of constant accuracy: statement

This file imports only Mathlib (through the protected files it imports) and is part of the audit surface.

* `MiddleSweepSeed`: the middle theorem with cost `k log(2k) log(2nk/θ)` in which the seed's `(1,1)` error is
  `θ² / (64 k²)`. It does not depend on the number `n` of sites. Compare `MiddleSweepSharp`
  (`MiddleStatement.lean`), where the error is only bounded below by a power of `θ / (nk)`.

The constant `sweepC q g` (`Results/Constants.lean`) depends only on the local dimension `q` and the sweep parameter
`g`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for consecutive sweeps after a seed of error `θ² / (64 k²)`.** -/
def MiddleSweepSeed : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g →
    ∀ (k n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 / 2 → G.Connected →
      ∃ N : ℕ, (N : ℝ) ≤ sweepC q g / 10 * rowA k n θ ∧
        MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 (θ ^ 2 / (64 * (k : ℝ) ^ 2))

end StrongKDesign

end
