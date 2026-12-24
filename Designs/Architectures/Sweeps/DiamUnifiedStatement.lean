import Architectures.Sweeps.DiamPathStatement
import StrongKDesign.LayeredSweepStatement

/-!
# Repeated sweeps of a bounded-degree graph: the diameter bound at every degree, statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n` sites with maximum degree at most `Δ` and diameter `D = G.diam`; the local dimension is
`q ≥ 2` and `0 < ε ≤ 1`. Put `α = 1` for `Δ ≤ q² + 1` and `α = log (q²) / log (Δ − 1)`, a number in `(0, 1)`, above
that degree (`diamAlpha`). Every count below is `C (D^α n^{1−α} + log (n / ε))` (`diamCount`), and the conclusion is
that every two-query experiment, of any query types, has advantage at most `ε`.

* `DiameterDesign`, part (i), `Δ ≠ q² + 1`: every schedule of gates on edges of `G` with `R` disjoint consecutive
  windows that each fire every edge of `G`, in any order, with arbitrary further gates on edges of `G`;
  `C = C(q, Δ)`.
* `DiameterDesign`, part (ii), `Δ = q² + 1`: `R` repetitions of one fixed layered sweep (`LayeredSweep G χ B₀`), with no
  other gates; `C = C(q, Δ, χ)`.
* `RepeatedSweepDesign`: for `R` repetitions of one fixed layered sweep the count holds at every degree,
  `C = C(q, Δ, χ)`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The exponent of the diameter: `1` for `Δ ≤ q² + 1`, and `log (q²) / log (Δ − 1)` above. -/
def diamAlpha (q Δ : ℕ) : ℝ := if Δ ≤ q ^ 2 + 1 then 1 else pathAlpha q Δ

/-- `D^α n^{1−α} + log (n / ε)`. -/
def diamCount (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) : ℝ :=
  (G.diam : ℝ) ^ diamAlpha q Δ * (n : ℝ) ^ (1 - diamAlpha q Δ) + Real.log ((n : ℝ) / ε)

/-- **The diameter bound for repeated sweeps, at every degree.** -/
def DiameterDesign : Prop :=
  ∀ (q Δ : ℕ) [NeZero q], 2 ≤ q →
    (Δ ≠ q ^ 2 + 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
        2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 0 < ε → ε ≤ 1 →
        (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) → C * diamCount q Δ G ε ≤ R →
        ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
          advantage S Q₁ Q₂ x ≤ ε) ∧
    (Δ = q ^ 2 + 1 → ∀ χ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (ε : ℝ) (R M : ℕ)
        (S : Fin M → Edge n),
        2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ → 0 < ε → ε ≤ 1 →
        List.ofFn S = (List.replicate R B₀).flatten → C * diamCount q Δ G ε ≤ R →
        ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
          advantage S Q₁ Q₂ x ≤ ε)

/-- **One fixed layered sweep repeated, at every degree.** -/
def RepeatedSweepDesign : Prop :=
  ∀ (q Δ χ : ℕ) [NeZero q], 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (ε : ℝ) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ → 0 < ε → ε ≤ 1 →
      List.ofFn S = (List.replicate R B₀).flatten → C * diamCount q Δ G ε ≤ R →
      ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        advantage S Q₁ Q₂ x ≤ ε

end StrongKDesign

end
