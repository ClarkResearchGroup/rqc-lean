import Designs.Model.LayeredSweepStatement
import Designs.Model.SweepStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Results.Constants
import Results.Definitions.CoherentDesigns
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong `k`-designs from sweeps of a graph

The schedule is fixed. In the three theorems on a repeated sweep the number of sweeps is a geometric term, which does
not depend on `k` or `ε`, plus a constant times `rowA k n ε = k log(2k) log(2nk/ε)`. In `SweepSharpDesign` and
`PeriodicProfileDesign` the constant is explicit, `sweepC q g` (`Results/Constants.lean`), which grows with the degree
like its square, up to logarithms. In the other theorems the constants `C` depend only on `q` and on the bounds on the
degree of the graph and on the number of layers of a sweep, not on `k`, `n`, `ε` or the graph.

* `SweepSharpDesign`: from a 2-design count `R₂` for sweeps of the graph to a `k`-design count. The first term is
  `2 ⌈R₂ (ε⁴ / (160000 k⁶))⌉`, the 2-design count at a smaller error, which depends on `k` and `ε`.
* `PeriodicDesign`: one sweep repeated. The geometric term is the smaller of `boundarySum G` and `sweepPhi q Δ G`.
* `RowDiam`: the case of maximum degree at most `q² + 1`, where the geometric term is the diameter.
* `PeriodicProfileDesign`: the count from the edge boundaries, with all constants explicit.
* `ChosenDesign`: a schedule chosen for the graph, `k` and `ε`, of depth `C (diam G + k log(2nk/ε))` at every bounded
  degree.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsCoherentDesign circuitLaw)

/-- **From 2-designs to `k`-designs, for sweeps of a graph.** `Pw` is a class of sweeps of the connected graph `G`:
each has every edge of `G`, no other gates, and each of its gates shares a site with at most `g` later and at most `g`
earlier gates. `R₂ ε'` consecutive sweeps of this class form a strong 2-design with error `ε'` (`K2Tiled`). Then a
circuit that contains `R ≥ 2 ⌈R₂ (ε⁴ / (160000 k⁶))⌉ + sweepC q g · k log(2k) log(2nk/ε)` consecutive sweeps of the
class is a coherent `ε`-approximate `k`-design. -/
def SweepSharpDesign : Prop :=
  ∀ (q g : ℕ), 2 ≤ q → 1 ≤ g →
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ B, Pw B → GraphSweep G g B) →
      K2Tiled n q Pw R₂ → HasWindows S 1 (Tiled R Pw) →
      2 * (⌈R₂ (ε ^ 4 / (160000 * (k : ℝ) ^ 6))⌉₊ : ℝ) + sweepC q g * rowA k n ε ≤ R →
      IsCoherentDesign (circuitLaw q S) k ε

/-- The geometric term of `PeriodicDesign`: `D = diam G` for `Δ − 1 ≤ q²`, and `D^α n^{1−α}` with
`α = log (q²) / log (Δ − 1)` above. -/
def sweepPhi (q Δ : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  if Δ ≤ q ^ 2 + 1 then (G.diam : ℝ)
  else (G.diam : ℝ) ^ pathAlpha q Δ * (n : ℝ) ^ (1 - pathAlpha q Δ)

/-- **Repeated sweep.** `B₀` has every edge of the connected graph `G` once, in at most `χ` layers of disjoint gates,
and `G` has maximum degree at most `Δ`. A circuit that contains
`R ≥ C (min (boundarySum G) (sweepPhi q Δ G) + k log(2k) log(2nk/ε))` consecutive repetitions of `B₀` is a coherent
`ε`-approximate `k`-design. `C` depends only on `q`, `Δ` and `χ`. -/
def PeriodicDesign : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * (min (boundarySum G) (sweepPhi q Δ G) + k * Real.log (2 * k) * Real.log (2 * n * k / ε)) ≤ R →
      IsCoherentDesign (circuitLaw q S) k ε

/-- **Repeated sweep, maximum degree at most `q² + 1`**: `R ≥ C (diam G + k log(2k) log(2nk/ε))` consecutive
repetitions suffice (corollary of `PeriodicDesign`). -/
def RowDiam : Prop :=
  ∀ (q Δ χ : ℕ), 2 ≤ q → Δ ≤ q ^ 2 + 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      C * ((G.diam : ℝ) + rowA k n ε) ≤ R → IsCoherentDesign (circuitLaw q S) k ε

/-- **Repeated sweep, count from the edge boundaries**, for a connected graph `G` of maximum degree at most `Δ`:
`R ≥ 48 Δ boundarySum G + sweepC q (2Δ + 1) · k log(2k) log(2nk/ε)` repetitions suffice. The count does not depend on
the number `χ` of layers of the sweep. -/
def PeriodicProfileDesign : Prop :=
  ∀ (q Δ : ℕ), 2 ≤ q →
    ∀ (k n χ : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (B₀ : List (Edge n)) (R M : ℕ)
      (S : Fin M → Edge n),
      2 ≤ k → 2 ≤ n → 0 < ε → ε ≤ 1 → G.Connected → (∀ v, G.degree v ≤ Δ) → LayeredSweep G χ B₀ →
      HasWindows S 1 (Tiled R (fun B => B = B₀)) →
      48 * Δ * boundarySum G + sweepC q (2 * Δ + 1) * rowA k n ε ≤ R →
      IsCoherentDesign (circuitLaw q S) k ε

end StrongKDesign

namespace StrongKDesign.Chosen

open StrongDesign
open ApproxDesign (IsCoherentDesign circuitLaw)

/-- **Coherent `k`-designs from a schedule chosen for the graph.** For every connected graph of maximum degree at most
`Δ`, every `k ≥ 2` and every `ε` there is a schedule of depth at most `C (diam G + k log (2nk/ε))` on the edges of the
graph that gives a coherent `ε`-approximate `k`-design. `C` depends only on `q` and `Δ`. -/
def ChosenDesign : Prop :=
  ∀ (q Δ : ℕ), 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ k → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧ (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + (k : ℝ) * Real.log (2 * n * k / ε)) ∧
          IsCoherentDesign (circuitLaw q S) k ε

end StrongKDesign.Chosen

end
