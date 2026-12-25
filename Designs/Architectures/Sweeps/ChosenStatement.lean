import StrongKDesign.Defs
import StrongDesign.LightconeStatement

/-!
# Two-copy mixing with a predetermined schedule, any bounded degree: statement

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

* `TwoDesignChosen`: for every `q ≥ 2` and degree bound `Δ` there is `C = C(q, Δ)` such that every connected graph `G`
  on `n ≥ 2` sites of maximum degree `≤ Δ` has, for every `0 < ε ≤ 1`, a fixed schedule `S` with gates on edges of `G`,
  made of at most `C (diam G + log (n / ε))` layers of disjoint gates, with strong `2`-error at most `ε`
  (`SErrLe (lawAvg S) 2 ε`, `StrongKDesign/Defs.lean`). The schedule may depend on `G` and `ε`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- **Strong 2-designs from a predetermined schedule** at any bounded degree: depth `O (diam G + log (n / ε))`. -/
def TwoDesignChosen : Prop :=
  ∀ q Δ : ℕ, 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ∧
          (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          SErrLe (lawAvg (q := q) S) 2 ε

end StrongKDesign

end
