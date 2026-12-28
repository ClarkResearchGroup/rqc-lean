import Designs.Graphs.CompleteTreeStatement
import Designs.Graphs.ExpansionStatement
import Designs.Graphs.GridDStatement
import Designs.Model.LayeredSweepStatement
import Designs.Model.SweepStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Results.Constants
import Results.Definitions.CoherentDesigns
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from sweeps: specific graphs

Corollaries of the theorems in `Sweeps/AnyGraph.lean` and of their proofs. `rowA k n ε = k log(2k) log(2nk/ε)`. Except
for the grid, `B₀` is a sweep that has every edge of the graph once, in at most `χ` layers of disjoint gates, and the
circuit contains `R` consecutive repetitions of `B₀`; other gates may come before and after.

* `RowGrid`: brickwork on the `D`-dimensional grid of side `L`; one-dimensional brickwork is `D = 1`.
* `RowPathCycle`: paths and cycles.
* `RowTree`, `RowDaryTree`: trees of maximum degree at most `q² + 1`; complete `b`-ary trees with `b ≤ q²`.
* `RowExpander`: graphs with edge expansion at least `h > 0`; no geometric term is left, and the dependence on the
  maximum degree and on `h` is explicit.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign circuitLaw)

/-- **Brickwork in `D` dimensions**, side `L`: `2 D s` layers with `s ≥ C (L + rowA k n ε)`, `n = L^D`, form a coherent
`ε`-approximate `k`-design. `C` depends only on `q` and `D`. -/
def RowGrid : Prop :=
  ∀ (q D : ℕ), 2 ≤ q → 1 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ (k L s M : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)),
      2 ≤ k → 2 ≤ L → 0 < ε → ε ≤ 1 → IsBrickOrder D σ →
      List.ofFn S = brickwork L D (2 * D * s) σ →
      C * ((L : ℝ) + rowA k (L ^ D) ε) ≤ s → IsCoherentDesign (circuitLaw q S) k ε

/-- **Paths and cycles** (connected graphs of degree at most `2`): `R ≥ C (n + rowA k n ε)` repetitions. `C` depends
only on `q` and `χ`. -/
def RowPathCycle : Prop :=
  ∀ (q χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ 2) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((n : ℝ) + rowA k n ε) ≤ R → IsCoherentDesign (circuitLaw q S) k ε

/-- **Trees of height `H`** and maximum degree at most `Δ ≤ q² + 1`: `R ≥ C (H + rowA k n ε)` repetitions. The
statement is for every connected graph of this degree in which all sites are within distance `H` of one site `r`. `C`
depends only on `q`, `Δ` and `χ`. -/
def RowTree : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (k n H : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → (∀ v, G.dist r v ≤ H) →
      LayeredSweep G χ B₀ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((H : ℝ) + rowA k n ε) ≤ R → IsCoherentDesign (circuitLaw q S) k ε

/-- The graph of the tree with parent map `par` and root `root`. -/
def daryGraph {n : ℕ} (root : Fin n) (par : Fin n → Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u ≠ root ∧ par u = v

/-- **Complete `b`-ary trees**, `2 ≤ b ≤ q²`: `R ≥ C · rowA k n ε` repetitions, because the height is at most of order
`log n`. `C` depends only on `q`, `b` and `χ`. -/
def RowDaryTree : Prop :=
  ∀ (q b χ : ℕ), 2 ≤ q → 2 ≤ b → b ≤ q ^ 2 → ∃ C : ℝ, 0 < C ∧
    ∀ (k n H : ℕ) (ε : ℝ) (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      IsDaryTree b H root par ht → 2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → LayeredSweep (daryGraph root par) χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * rowA k n ε ≤ R → IsCoherentDesign (circuitLaw q S) k ε

/-- **Expanders**: for maximum degree at most `Δ` and edge expansion at least `h > 0`,
`R ≥ (96 Δ / h + sweepC q (2Δ + 1)) · rowA k n ε` repetitions. The count does not depend on the number `χ` of layers. -/
def RowExpander : Prop :=
  ∀ (q Δ : ℕ) (h : ℝ), 2 ≤ q → 0 < h →
    ∀ (k n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → EdgeExpansionGe G h →
      LayeredSweep G χ B₀ → HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      (96 * Δ / h + sweepC q (2 * Δ + 1)) * rowA k n ε ≤ R → IsCoherentDesign (circuitLaw q S) k ε

end StrongKDesign

end
