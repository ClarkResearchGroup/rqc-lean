import StrongKDesign.Defs
import StrongDesign.LightconeStatement

/-!
# Two-copy mixing with a predetermined schedule, any bounded degree: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

* `TwoDesignChosen`: for every `q ≥ 2` and degree bound `Δ` there is `C = C(q, Δ)` such that every connected graph `G`
  on `n ≥ 2` sites of maximum degree `≤ Δ` has, for every `0 < ε ≤ 1`, a fixed schedule `S` with gates on edges of `G`,
  made of at most `C (diam G + log (n / ε))` layers of disjoint gates, such that every two-query experiment, of any
  query types, has advantage at most `ε`. The schedule may depend on `G` and `ε`.
* `ChosenSchedule`: for every `q ≥ 2` and degree bound `Δ` there is `C = C(q, Δ)` such that every connected graph `G`
  on `n ≥ 2` sites of maximum degree `≤ Δ` has, for every `0 < z ≤ 1`, a fixed schedule `S` with gates on edges of `G`,
  made of at most `C (diam G + log (n / z))` layers of disjoint gates, with strong `2`-error `≤ z` and `(1,1)` error
  `≤ z` in both orders. The schedule may depend on `G` and `z`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong 2-designs from a predetermined schedule** at any bounded degree: depth `O (diam G + log (n / ε))`. -/
def TwoDesignChosen : Prop :=
  ∀ (q Δ : ℕ) [NeZero q], 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ∧
          (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          ∀ (Q₁ Q₂ : Query) (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α), advantage S Q₁ Q₂ x ≤ ε

/-- **Two-copy mixing with a predetermined schedule** at any bounded degree, in depth `O (diam G + log (n / z))`. -/
def ChosenSchedule : Prop :=
  ∀ q Δ : ℕ, 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ z : ℝ, 0 < z → z ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + Real.log ((n : ℝ) / z)) ∧
          (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          SErrLe (lawAvg (q := q) S) 2 z ∧ MErrLe (q := q) S z

end StrongKDesign

end
