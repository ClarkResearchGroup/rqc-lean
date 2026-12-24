import StrongKDesign.Defs
import StrongKDesign.Middle.PathGap
import StrongDesign.LightconeStatement

/-!
# Strong `k`-designs from a designed schedule on any bounded-degree graph: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`G` is a connected graph on `n ≥ 2` sites with maximum degree at most `Δ`. The schedule `S` is fixed before the gates are
drawn and may depend on `q`, `G`, `k` and `ε`; its gates are edges of `G`, grouped into `R` layers of disjoint gates
(`IsLayered`), with independent Haar gates on `U(q²)`. `SErrLe (lawAvg S) k ε` is strong `k`-design error at most `ε`
(all queries `U, Uᵀ, U†, Ū`, adaptive, half trace norm).

## Statements

* `ChosenDesign`: for all `q ≥ 2`, `Δ` and `γ > 0` there is `C` such that for all `k ≥ 2`, `n ≥ 2`, `G` and `0 < ε ≤ 1`,
  under `PathGapGe q k γ`, there is such a schedule with `R ≤ C (diam G + k log (2 n k / ε))`. The constant does not depend
  on `k`, `n`, `ε` or the graph.
* `ChosenDesignGap`: the same without a gap hypothesis; here `C` depends on `k` as well (through `pathGap q k`).

There is no relation between `Δ` and `q`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

/-- **Strong `k`-designs from a designed schedule** on any connected graph of bounded degree, in depth
`O (diam G + k log (n k / ε))`. The constant is chosen after `q, Δ, γ` and before `k, n, G, ε`. -/
def ChosenDesign : Prop :=
  ∀ (q Δ : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ k → 2 ≤ n → PathGapGe q k γ → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          SErrLe (lawAvg (q := q) S) k ε

/-- **The same without a gap hypothesis**, with a constant that depends on `k`. -/
def ChosenDesignGap : Prop :=
  ∀ (q k Δ : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          SErrLe (lawAvg (q := q) S) k ε

end Chosen

end StrongKDesign

end
