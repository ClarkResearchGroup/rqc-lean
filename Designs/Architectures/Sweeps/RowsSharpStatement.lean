import Architectures.Sweeps.DiamStatement
import Architectures.Tree.GraphStatement
import StrongDesign.Brickwork.GridDStatement
import StrongKDesign.Graph.ExpanderDefs
import Architectures.Sweeps.ProfileStatement
import StrongKDesign.SweepStatement

/-!
# Table rows for one fixed sweep, cost `k log(2k)`: statements

This file imports only Mathlib (through the Statement files it imports) and is part of the audit surface.

`A = rowA k n ε = k log(2k) log(2nk/ε)`. A fixed sweep `B₀` is a `LayeredSweep` of `G` (every edge once, at most `χ`
matching layers); the schedule contains `R` consecutive copies of `B₀` and has strong `k`-error at most `ε`. In the rows
with a hypothesis `PathGapGe q k γ` the constant `C` does not depend on `k`, `n` or `ε`.

* `RowDiam`: `∆ ≤ q² + 1`, `R ≥ C (diam G + A)`;
* `RowPathCycle`: `∆ ≤ 2` (paths and cycles), `R ≥ C (n + A)`;
* `RowTree`: `∆ ≤ q² + 1` and every site within distance `H` of a root (trees of height `H`), `R ≥ C (H + A)`;
* `RowDaryTree`: the complete `b`-ary tree, `2 ≤ b ≤ q²`, `R ≥ C A`;
* `RowExpanderW`: edge expansion `≥ h` gives `W_G ≤ (2∆ − 1)(1 + log n) / h`;
* `RowExpander`: edge expansion `≥ h`, any degree bound `∆`, `R ≥ C A`;
* `RowGrid`: `D`-dimensional brickwork on `L^D` sites, `s ≥ C (L + A)` periods of `2D` layers.

The `…FixedK` versions have no hypothesis on the path gap, `C` depends on `k`, and `A` is replaced by a logarithm.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- `A = k log(2k) log(2nk/ε)`. -/
def rowA (k n : ℕ) (ε : ℝ) : ℝ := k * Real.log (2 * k) * Real.log (2 * n * k / ε)

/-- The graph of the tree with parent map `par` and root `root`. -/
def daryGraph {n : ℕ} (root : Fin n) (par : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u ≠ root ∧ par u = v

/-- **Degree at most `q² + 1`**: depth of order `diam G + A`. -/
def RowDiam : Prop :=
  ∀ (q Δ χ : ℕ) (γ : ℝ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((G.diam : ℝ) + rowA k n ε) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- **Paths and cycles** (connected graphs of degree at most `2`). -/
def RowPathCycle : Prop :=
  ∀ (q χ : ℕ) (γ : ℝ), 2 ≤ q → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ 2) → LayeredSweep G χ B₀ →
      PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((n : ℝ) + rowA k n ε) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- **Trees of height `H`** and maximum degree at most `q² + 1` (more generally, any such graph of radius `≤ H`). -/
def RowTree : Prop :=
  ∀ (q Δ χ : ℕ) (γ : ℝ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n H : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      LayeredSweep G χ B₀ → PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((H : ℝ) + rowA k n ε) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- **Complete `b`-ary trees**, `2 ≤ b ≤ q²`. -/
def RowDaryTree : Prop :=
  ∀ (q b χ : ℕ) (γ : ℝ), 2 ≤ q → 2 ≤ b → b ≤ q ^ 2 → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k n H : ℕ) (ε : ℝ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      IsDaryTree b H root par ht → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → LayeredSweep (daryGraph root par) χ B₀ →
      PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * rowA k n ε ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- Edge expansion bounds the matching profile weight. -/
def RowExpanderW : Prop :=
  ∀ (n Δ : ℕ) (h : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ Δ → 0 < h → (∀ v, G.degree v ≤ Δ) →
    EdgeExpansionGe G h → profileW G ≤ (2 * (Δ : ℝ) - 1) * (1 + Real.log n) / h

/-- **Bounded-degree expanders.** -/
def RowExpander : Prop :=
  ∀ (q Δ : ℕ) (γ h : ℝ), 2 ≤ q → 0 < γ → 0 < h → ∃ C : ℝ, 0 < C ∧
    ∀ (k n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      LayeredSweep G χ B₀ → PathGapGe q k γ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * rowA k n ε ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- **Brickwork in `D` dimensions.** The depth is `2 D s` layers. -/
def RowGrid : Prop :=
  ∀ (q D : ℕ) (γ : ℝ), 2 ≤ q → 1 ≤ D → 0 < γ → ∃ C : ℝ, 0 < C ∧
    ∀ (k L s M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
      2 ≤ k → 2 ≤ L → 0 < ε → ε ≤ 1 → PathGapGe q k γ → IsBrickOrder D σ →
      List.ofFn S = brickwork L D (2 * D * s) σ →
      C * ((L : ℝ) + rowA k (L ^ D) ε) ≤ s → SErrLe (lawAvg (q := q) S) k ε

/-! ## One fixed `k`, no hypothesis on the path gap -/

/-- `RowDiam` for one `k`. -/
def RowDiamFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- `RowPathCycle` for one `k`. -/
def RowPathCycleFixedK : Prop :=
  ∀ (q χ k : ℕ), 2 ≤ q → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ 2) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((n : ℝ) + Real.log (1 / ε)) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- `RowTree` for one `k`. -/
def RowTreeFixedK : Prop :=
  ∀ (q Δ χ k : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n H : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      LayeredSweep G χ B₀ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((H : ℝ) + Real.log ((n : ℝ) / ε)) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- `RowDaryTree` for one `k`. -/
def RowDaryTreeFixedK : Prop :=
  ∀ (q b χ k : ℕ), 2 ≤ q → 2 ≤ b → b ≤ q ^ 2 → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (n H : ℕ) (ε : ℝ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      IsDaryTree b H root par ht → 2 ≤ n → 0 < ε → ε ≤ 1 → LayeredSweep (daryGraph root par) χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * Real.log ((n : ℝ) / ε) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- `RowExpander` for one `k`. -/
def RowExpanderFixedK : Prop :=
  ∀ (q Δ k : ℕ) (h : ℝ), 2 ≤ q → 2 ≤ k → 0 < h → ∃ C : ℝ, 0 < C ∧
    ∀ (n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      LayeredSweep G χ B₀ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * Real.log ((n : ℝ) / ε) ≤ R → SErrLe (lawAvg (q := q) S) k ε

/-- `RowGrid` for one `k`. -/
def RowGridFixedK : Prop :=
  ∀ (q D k : ℕ), 2 ≤ q → 1 ≤ D → 2 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (L s M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
      2 ≤ L → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D (2 * D * s) σ →
      C * ((L : ℝ) + Real.log (1 / ε)) ≤ s → SErrLe (lawAvg (q := q) S) k ε

end StrongKDesign

end
