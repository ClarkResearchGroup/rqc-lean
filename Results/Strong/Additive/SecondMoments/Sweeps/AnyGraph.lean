import Designs.Model.LayeredSweepStatement
import Designs.Model.SweepStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.TwoQueries.WindowStatement
import Designs.Model.WindowsStatement
import Results.Constants
import Results.Definitions.Designs
import Results.Definitions.Laws

/-!
# Strong 2-designs from sweeps of a graph

The schedule is fixed and is counted in sweeps: a sweep is a window of consecutive gates that contains every edge of
the graph. Constants may depend on `q` and on the bound on the degree.

* `DiameterDesign`: a number of sweeps of order `diam G + log (n/ε)` is enough for maximum degree at most `q² + 1`;
  above that degree the count is `D^α n^(1−α) + log (n/ε)` with `D = diam G` and an exponent `α < 1` (`diamCount`).
  The sweeps may differ from each other. In the case `Δ = q² + 1` every sweep fires each edge exactly once, in any
  order, and there are no other gates.
* `RepeatedSweepDesign`: consecutive sweeps that fire each edge exactly once, for every degree; one fixed sweep
  repeated is an example.
* `ProfileK2`: a count from the edge boundaries of the graph, with explicit constants. The sweeps may differ.
* `TwoDesignChosen`: not a repeated sweep, but a schedule chosen for the graph, `q` and `ε`. It has depth of order
  `diam G + log (n/ε)` at every bounded degree.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign circuitLaw)

/-- **Sweeps of a graph, count from the diameter.** Let `G` be connected with maximum degree at most `Δ`. A circuit
whose gates are all on edges of `G` is a strong `ε`-approximate 2-design if it contains `R ≥ C · diamCount q Δ G ε`
disjoint windows of consecutive gates, each with every edge of `G` at least once. In the case `Δ = q² + 1` the
circuit must consist of `R` consecutive windows with every edge of `G` exactly once (`FiresOnce`). The order of the
gates in a window is arbitrary, the windows may differ from each other, and `C` depends only on `q` and `Δ`. -/
def DiameterDesign : Prop :=
  ∀ (q Δ : ℕ) [NeZero q], 2 ≤ q →
    (Δ ≠ q ^ 2 + 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
        2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 0 < ε → ε ≤ 1 →
        (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) → C * diamCount q Δ G ε ≤ R →
        IsStrongDesign (circuitLaw q S) 2 ε) ∧
    (Δ = q ^ 2 + 1 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
        2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 0 < ε → ε ≤ 1 →
        Tiled R (FiresOnce G) (List.ofFn S) → C * diamCount q Δ G ε ≤ R →
        IsStrongDesign (circuitLaw q S) 2 ε)

/-- **Sweeps with every edge once, count from the diameter** (corollary of `DiameterDesign`). The circuit consists of
`R ≥ C · diamCount q Δ G ε` consecutive sweeps. Each of them has every edge of `G` exactly once, in any order, and the
order may differ from sweep to sweep; one fixed sweep repeated `R` times is an example. Such a circuit is a strong
`ε`-approximate 2-design. `Δ` is any bound on the degree, and `C` depends only on `q` and `Δ`. -/
def RepeatedSweepDesign : Prop :=
  ∀ (q Δ : ℕ) [NeZero q], 2 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (R M : ℕ) (S : Fin M → Edge n),
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) → 0 < ε → ε ≤ 1 →
      Tiled R (FiresOnce G) (List.ofFn S) → C * diamCount q Δ G ε ≤ R →
      IsStrongDesign (circuitLaw q S) 2 ε

/-- **Sweeps of a graph, count from the edge boundaries.** In a connected graph of maximum degree at most `Δ`,
`boundaryR₂ Δ G ε = 24 Δ ∑_{s ≤ n/2} 1/b(s) + 26 log (2n/ε)` windows that each have every edge of `G` at least once
give a strong `ε`-approximate 2-design; `b(s)` is the least number of edges between a set and its complement when both
have at least `s` sites (`edgeProfile`). The windows need not be equal, and other gates may fire between them. -/
def ProfileK2 : Prop :=
  ∀ (n q Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → 2 ≤ q → G.Connected →
    (∀ v, G.degree v ≤ Δ) → K2Windows n q (CoversG G) (boundaryR₂ Δ G)

/-- **A schedule chosen for the graph.** For every connected graph of maximum degree at most `Δ` and every `ε` there
is a schedule of depth at most `C (diam G + log (n/ε))` on the edges of the graph that gives a strong `ε`-approximate
2-design. `C` depends only on `q` and `Δ`. -/
def TwoDesignChosen : Prop :=
  ∀ q Δ : ℕ, 2 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → (∀ v, G.degree v ≤ Δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (L R : ℕ) (S : Fin L → Edge n), IsLayered S R ∧
          (R : ℝ) ≤ C * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ∧
          (∀ i, G.Adj (S i).1.1 (S i).1.2) ∧
          IsStrongDesign (circuitLaw q S) 2 ε

end StrongKDesign

end
