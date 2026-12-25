import Designs.Graphs.CompleteTreeStatement
import Designs.Graphs.ExpansionStatement
import Designs.Graphs.GridDStatement
import Designs.Model.SweepStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamStatement
import Results.Definitions.Laws
import Results.Strong.Additive.HigherMoments.Sweeps.Architectures

/-!
# Table rows for one fixed sweep, one `k`: statements

This file imports only Mathlib (through the Statement files it imports).
The proofs are in `Misc/Designs/Architectures/Sweeps/RowsSharp.lean`.

`RowDiamFixedK`, `RowPathCycleFixedK`, `RowTreeFixedK`, `RowDaryTreeFixedK`, `RowExpanderFixedK`, `RowGridFixedK`: the
statements of `Results/Strong/Additive/HigherMoments/Sweeps/Architectures.lean` for one `k`. `C` depends on
`k`, and `A = k log(2k) log(2nk/ε)` is replaced by a logarithm.

Superseded: they follow from the statements without the suffix, whose constant does not depend on `k`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- `RowDiam` for one `k`. -/
def RowDiamFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ≤ R → IsStrongDesign (circuitLaw q S) k ε

/-- `RowPathCycle` for one `k`. -/
def RowPathCycleFixedK : Prop :=
  ∀ (q χ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ 2) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((n : ℝ) + Real.log (1 / ε)) ≤ R → IsStrongDesign (circuitLaw q S) k ε

/-- `RowTree` for one `k`. -/
def RowTreeFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n H : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      LayeredSweep G χ B₀ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((H : ℝ) + Real.log ((n : ℝ) / ε)) ≤ R → IsStrongDesign (circuitLaw q S) k ε

/-- `RowDaryTree` for one `k`. -/
def RowDaryTreeFixedK : Prop :=
  ∀ (q b χ k : ℕ), 2 ≤ q → 2 ≤ b → b ≤ q ^ 2 → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n H : ℕ) (ε : ℝ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      IsDaryTree b H root par ht → 2 ≤ n → 0 < ε → ε ≤ 1 → LayeredSweep (daryGraph root par) χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * Real.log ((n : ℝ) / ε) ≤ R → IsStrongDesign (circuitLaw q S) k ε

/-- `RowExpander` for one `k`. -/
def RowExpanderFixedK : Prop :=
  ∀ (q Δ k : ℕ) (h : ℝ), 2 ≤ q → 2 ≤ k → 0 < h → ∃ C : ℝ, 0 < C ∧
    ∀ (n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      LayeredSweep G χ B₀ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * Real.log ((n : ℝ) / ε) ≤ R → IsStrongDesign (circuitLaw q S) k ε

/-- `RowGrid` for one `k`. -/
def RowGridFixedK : Prop :=
  ∀ (q D k : ℕ), 2 ≤ q → 1 ≤ D → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (L s M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
      2 ≤ L → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
      C * ((L : ℝ) + Real.log (1 / ε)) ≤ s → IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign

end
