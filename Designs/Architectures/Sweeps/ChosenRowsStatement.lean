import StrongKDesign.Defs
import StrongKDesign.Middle.PathGap
import StrongKDesign.Graph.ExpanderDefs
import StrongDesign.LightconeStatement

/-!
# Table rows for designed schedules: trees, expanders, all-to-all: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`L = log (2 n k / ε)`. In each row a schedule `S` of two-site gates is fixed before the gates are drawn and may depend on
`q`, the graph, `k` and `ε`; it consists of `R` layers of disjoint gates (`IsLayered`), and `SErrLe (lawAvg S) k ε` is
strong `k`-design error at most `ε`.

* `ChosenRowTree`: gates on the edges of a connected graph of maximum degree `≤ Δ` with every site within distance `H`
  of a root (trees of height `H`), `R ≤ C (H + k L)`;
* `ChosenRowExpander`: gates on the edges of a connected graph of maximum degree `≤ Δ` and edge expansion `≥ h`,
  `R ≤ C k L`;
* `ChosenRowComplete`: all-to-all (any pair of sites may be a gate), `R ≤ C k L` for every `n ≥ 2`.

The constants are chosen before `k, n, ε` and the graph, under `PathGapGe q k γ`. The `…FixedK` versions have no
hypothesis on the path gap, `C` depends on `k`, and `k L` is replaced by `log (n / ε)`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign

/-- **Trees of height `H`** (more generally, connected graphs of bounded degree and radius `≤ H`):
depth `O (H + k log (n k / ε))`. -/
def ChosenRowTree : Prop :=
  ∀ (q Δ : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n H : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n),
      2 ≤ k → 2 ≤ n → PathGapGe q k γ → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((H : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          SErrLe (lawAvg (q := q) S) k ε

/-- **Bounded-degree expanders**: depth `O (k log (n k / ε))`. -/
def ChosenRowExpander : Prop :=
  ∀ (q Δ : ℕ) (γ h : ℝ), 2 ≤ q → 0 < γ → 0 < h → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ k → 2 ≤ n → PathGapGe q k γ → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((k : ℝ) * Real.log (2 * n * k / ε)) ∧
          SErrLe (lawAvg (q := q) S) k ε

/-- **All-to-all**: a designed schedule of depth `O (k log (n k / ε))` on every number of sites `n ≥ 2`. -/
def ChosenRowComplete : Prop :=
  ∀ (q : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ), 2 ≤ k → 2 ≤ n → PathGapGe q k γ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
          (R : ℝ) ≤ C * ((k : ℝ) * Real.log (2 * n * k / ε)) ∧
          SErrLe (lawAvg (q := q) S) k ε

/-! ## One fixed `k`, no hypothesis on the path gap -/

/-- `ChosenRowTree` for one `k`. -/
def ChosenRowTreeFixedK : Prop :=
  ∀ (q Δ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n H : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((H : ℝ) + Real.log ((n : ℝ) / ε)) ∧
          SErrLe (lawAvg (q := q) S) k ε

/-- `ChosenRowExpander` for one `k`. -/
def ChosenRowExpanderFixedK : Prop :=
  ∀ (q Δ k : ℕ) (h : ℝ), 2 ≤ q → 2 ≤ k → 0 < h → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * Real.log ((n : ℝ) / ε) ∧
          SErrLe (lawAvg (q := q) S) k ε

/-- `ChosenRowComplete` for one `k`. -/
def ChosenRowCompleteFixedK : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
        (R : ℝ) ≤ C * Real.log ((n : ℝ) / ε) ∧
        SErrLe (lawAvg (q := q) S) k ε

end Chosen

end StrongKDesign

end
