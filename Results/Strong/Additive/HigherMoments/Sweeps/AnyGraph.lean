import Designs.Model.LayeredSweepStatement
import Designs.Model.SweepStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from sweeps of a graph

The schedule is fixed. In the three theorems on a repeated sweep the number of sweeps is a geometric term, which does
not depend on `k` or `ε`, plus a constant times `k log(2k) log(2nk/ε)`. The constants `C` depend only on `q` and on
the bounds on the degree of the graph and on the number of layers of a sweep, not on `k`, `n`, `ε` or the graph.

* `SweepSharpDesign`: from a 2-design count `R₂` for sweeps of the graph to a `k`-design count. The first term is
  `2 ⌈R₂ (c ε⁴ / k⁶)⌉`, the 2-design count at a smaller error, which depends on `k` and `ε`.
* `PeriodicDesign`: one sweep repeated. The geometric term is the smaller of `boundarySum G` and `sweepPhi q Δ G`.
* `RowDiam`: the case of maximum degree at most `q² + 1`, where the geometric term is the diameter.
* `PeriodicProfileDesign`: the count from the edge boundaries with an explicit geometric term.
* `ChosenDesign`: a schedule chosen for the graph, `k` and `ε`, of depth `C (diam G + k log(2nk/ε))` at every bounded
  degree.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Strong `k`-designs from strong 2-designs, cost `k log(2k) log(2nk/ε)`.** A schedule that contains
`R ≥ 2 ⌈R₂ (c ε⁴ / k⁶)⌉ + C k log(2k) log(2nk/ε)` consecutive sweeps in `Pw` is a strong `ε`-approximate
`k`-design. -/
def SweepSharpDesign : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ B, Pw B → GraphSweep G g B) →
      K2Tiled n q Pw R₂ → HasWindows S 1 (Tiled R Pw) →
      2 * (⌈R₂ (c * ε ^ 4 / (k : ℝ) ^ 6)⌉₊ : ℝ) + C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ R →
      IsStrongDesign (circuitLaw q S) k ε

/-- `Φ(G)`: the diameter for `Δ − 1 ≤ q²`, and `D^α n^{1−α}` with `α = log (q²) / log (Δ − 1)` above. -/
def sweepPhi (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  if Δ ≤ q ^ 2 + 1 then (G.diam : ℝ)
  else (G.diam : ℝ) ^ pathAlpha q Δ * (n : ℝ) ^ (1 - pathAlpha q Δ)

/-- **Repeated sweep.** `R` repetitions of one sweep of all edges of a connected graph of maximum degree at most `Δ`
form a strong `ε`-approximate `k`-design if `R ≥ C (min (boundarySum G) (sweepPhi q Δ G) + k log(2k) log(2nk/ε))`. -/
def PeriodicDesign : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (boundarySum G) (sweepPhi q Δ G) + k * Real.log (2 * k) * Real.log (2 * n * k / ε)) ≤ R →
      IsStrongDesign (circuitLaw q S) k ε

/-- **Degree at most `q² + 1`**: depth of order `diam G + A`. -/
def RowDiam : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((G.diam : ℝ) + rowA k n ε) ≤ R → IsStrongDesign (circuitLaw q S) k ε

/-- **Repeated sweep, count from the edge boundaries**, with an explicit constant in front of the geometric term:
`R ≥ 48 Δ boundarySum G + C k log(2k) log(2nk/ε)` repetitions suffice. -/
def PeriodicProfileDesign : Prop :=
  ∀ (q Δ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      48 * Δ * boundarySum G + C * k * Real.log (2 * k) * Real.log (2 * n * k / ε) ≤ R →
      IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign

namespace StrongKDesign.Chosen

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Strong `k`-designs from a designed schedule** on any connected graph of bounded degree, in depth
`O (diam G + k log (n k / ε))`. The constant is chosen after `q, Δ` and before `k, n, G, ε`. -/
def ChosenDesign : Prop :=
  ∀ (q Δ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          IsStrongDesign (circuitLaw q S) k ε

end StrongKDesign.Chosen

end
