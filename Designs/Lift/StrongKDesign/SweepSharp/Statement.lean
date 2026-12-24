import StrongKDesign.SweepStatement

/-!
# Consecutive sweeps of a connected graph, with cost `k log(2k)`: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

* `MiddleSweepSharp`: fix the local dimension `q` and the sweep parameter `g`. There is a constant `C`, independent of `k`, `n`, `θ` and the graph, such that after a seed of `(1,1)` error `η`, with
  `log (1/η) ≤ C log (2nk/θ)`, at most `C k log(2k) log(2nk/θ)` consecutive sweeps bring every sector `p + p' ≤ k` within
  half-norm `θ` of Haar, in both orders of seed and sweeps.

The dependence on `k` is explicit. A graph of maximum degree `Δ` with sweeps of `χ` matching layers has `g ≤ 2 (Δ - 1)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Middle theorem for consecutive sweeps with cost `k log(2k) log(2nk/θ)`.** -/
def MiddleSweepSharp : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 / 2 → G.Connected →
      ∃ (N : ℕ) (η : ℝ), (N : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ∧
        0 < η ∧ Real.log (1 / η) ≤ C * Real.log (2 * n * k / θ) ∧
        MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 η

end StrongKDesign

end
