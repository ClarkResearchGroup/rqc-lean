import Designs.Model.LayeredSweepStatement
import Designs.Model.SweepStatement

/-!
# Two-copy count from the diameter for sweeps with every edge once: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ`, where `Δ − 1 ≤ q²`, and diameter `D = G.diam`.
A sweep is a list of gates on edges of `G` in which every edge of `G` occurs exactly once, in any order (`FiresOnce`).

* `DiameterSweeps`: `C (D + log (n / ε))` consecutive sweeps form a strong `2`-design with error `ε`. The sweeps may
  differ from each other, there are no gates between them, and `C` depends only on `q` and `Δ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Diameter depth up to the critical degree.** For `Δ − 1 ≤ q²`, consecutive sweeps that each fire every edge
once, in any order, give a strong `2`-design with error `ε` after `C (D + log (n / ε))` sweeps, `C = C(q, Δ)`. -/
def DiameterSweeps : Prop :=
  ∀ q Δ : ℕ, 2 ≤ q → Δ ≤ q ^ 2 + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      K2Tiled n q (FiresOnce G) (fun ε => C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)))

end StrongKDesign

end
