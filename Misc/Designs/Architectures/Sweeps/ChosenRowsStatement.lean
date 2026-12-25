import Designs.ApproxDesign.LawStatement
import Designs.Strong.Additive.HigherMoments.Sweeps.Chosen.ArchitecturesStatement

/-!
# Table rows for designed schedules, one `k`: statements

This file imports only Mathlib (through the Statement files it imports).
The proofs are in `Misc/Designs/Architectures/Sweeps/ChosenRows.lean`.

`ChosenRowTreeFixedK`, `ChosenRowExpanderFixedK`, `ChosenRowCompleteFixedK`: the statements of
`Designs/Strong/Additive/HigherMoments/Sweeps/Chosen/ArchitecturesStatement.lean` for one `k`. `C` depends on `k`, and
`k log(2nk/ε)` is replaced by `log(n/ε)`.

Superseded: they follow from the statements without the suffix, whose constant does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

namespace Chosen

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- `ChosenRowTree` for one `k`. -/
def ChosenRowTreeFixedK : Prop :=
  ∀ (q Δ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n H : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((H : ℝ) + Real.log ((n : ℝ) / ε)) ∧
          IsStrongDesign (circuitLaw q S) k ε

/-- `ChosenRowExpander` for one `k`. -/
def ChosenRowExpanderFixedK : Prop :=
  ∀ (q Δ k : ℕ) (h : ℝ), 2 ≤ q → 2 ≤ k → 0 < h → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * Real.log ((n : ℝ) / ε) ∧
          IsStrongDesign (circuitLaw q S) k ε

/-- `ChosenRowComplete` for one `k`. -/
def ChosenRowCompleteFixedK : Prop :=
  ∀ (q k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
        (R : ℝ) ≤ C * Real.log ((n : ℝ) / ε) ∧
        IsStrongDesign (circuitLaw q S) k ε

end Chosen

end StrongKDesign

end
