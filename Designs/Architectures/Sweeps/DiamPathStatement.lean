import StrongDesign.UnifiedStatement
import StrongKDesign.SweepStatement

/-!
# Two-copy count above the degree threshold: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ`, where `Δ − 1 > q²`, and diameter `D = G.diam`.
Put `α = log (q²) / log (Δ − 1)`, a number in `(0, 1)`. A sweep is a list of gates on edges of `G` that fires
every edge of `G`, in any order and any number of times (`EdgeSweep G`).

* `PathPowerK2`: `C (D^α n^{1−α} + log (n / ε))` consecutive sweeps give strong `2`-error and mixed `(1,1)` error at most `ε`;
  `C` depends only on `q` and `Δ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The exponent `α = log (q²) / log (Δ − 1)`. -/
def pathAlpha (q Δ : ℕ) : ℝ := Real.log ((q : ℝ) ^ 2) / Real.log ((Δ : ℝ) - 1)

/-- Every gate is on an edge of `G` and every edge of `G` fires. -/
def EdgeSweep {n : ℕ} (G : SimpleGraph (Fin n)) (B : List (Edge n)) : Prop :=
  CoversG G B ∧ ∀ e ∈ B, G.Adj e.1.1 e.1.2

/-- **The `D^α n^{1−α}` bound.** For `Δ − 1 > q²`, `C (D^α n^{1−α} + log (n / ε))` consecutive sweeps give a strong `2`-design
with error `ε`, `C = C(q, Δ)`. -/
def PathPowerK2 : Prop :=
  ∀ q Δ : ℕ, 2 ≤ q → q ^ 2 + 1 < Δ →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      K2Tiled n q (EdgeSweep G) (fun ε =>
        C * ((G.diam : ℝ) ^ pathAlpha q Δ * (n : ℝ) ^ (1 - pathAlpha q Δ) + Real.log ((n : ℝ) / ε)))

end StrongKDesign

end
