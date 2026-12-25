import Designs.Model.LayeredSweepStatement
import Designs.Model.SweepStatement

/-!
# Two-copy count for a fixed sweep from the diameter: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ`, where `Δ − 1 ≤ q²`, and diameter `D = G.diam`.
`B₀` is a fixed sweep: its gates are edges of `G`, every edge of `G` occurs exactly once, and `B₀` is a concatenation of
at most `χ` layers of vertex-disjoint gates (`LayeredSweep`).

* `DiameterSweeps`: `C (D + log (n / ε))` consecutive repetitions of `B₀` form a strong `2`-design with error `ε`, with
  no gates between the repetitions; `C` depends only on `q`, `Δ` and `χ`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Diameter depth up to the critical degree.** For `Δ − 1 ≤ q²`, repetitions of one fixed sweep `B₀` give a strong
`2`-design with error `ε` after `C (D + log (n / ε))` repetitions, `C = C(q, Δ, χ)`. -/
def DiameterSweeps : Prop :=
  ∀ q Δ χ : ℕ, 2 ≤ q → Δ ≤ q ^ 2 + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      K2Tiled n q (fun B => B = B₀) (fun ε => C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)))

end StrongKDesign

end
