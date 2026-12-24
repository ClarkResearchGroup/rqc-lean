import StrongKDesign.SweepStatement

/-!
# Consecutive sweeps of a connected graph after a seed of constant accuracy: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

* `MiddleSweepSeed`: the middle theorem with cost `k log(2k) log(2nk/θ)` in which the seed's `(1,1)` error is
  `c θ² / k²`. It does not depend on the number `n` of sites. Compare `MiddleSweepSharp`
  (`SweepSharp/Statement.lean`), where the error is only bounded below by a power of `θ / (nk)`.

The constants `C` and `c` depend only on the local dimension `q`, the sweep parameter `g` and the lower bound `γ > 0`
on the path gap.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for consecutive sweeps after a seed of error `c θ² / k²`.** -/
def MiddleSweepSeed : Prop :=
  ∀ (q g : ℕ) (γ : ℝ), 2 ≤ q → 1 ≤ g → 0 < γ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (k n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 / 2 → G.Connected →
      PathGapGe q k γ →
      ∃ N : ℕ, (N : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ∧
        MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 (c * θ ^ 2 / (k : ℝ) ^ 2)

end StrongKDesign

end
