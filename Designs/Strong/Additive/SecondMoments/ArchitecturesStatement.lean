import Designs.Graphs.GridDStatement
import Designs.Model.AllToAllStatement
import Designs.Model.MatchingStatement
import Designs.Model.MinCutStatement
import Designs.Model.RandomEdgeStatement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement
import Results.Constants
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Strong 2-designs, architecture by architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is an audit surface; the proofs are in
`Architectures.lean`. Gates are independent Haar unitaries on `U(q²)`, `q ≥ 2`, on `n ≥ 2` sites, and
`0 < ε ≤ 1`. "Strong 2-design with error `ε`" means `ApproxDesign.IsStrongDesign ν 2 ε`
(`Results/Definitions/Designs.lean`): with two queries to any of `U, Uᵀ, U†, Ū`, a unitary drawn from `ν` is told
apart from a Haar random one with probability at most `1/2 + ε/2`. The measure `ν` is the law of the circuit
(`Results/Definitions/Laws.lean`, `Results/Definitions/ScheduleLaw.lean`): `circuitLaw q S` for a
fixed schedule `S`, `randomEdgeLaw q w T` for `T` independent edges with weights `w`, `scheduleLaw q X` for any other
random schedule `X`. The two statements about queries in the same direction bound the advantage of those experiments
only. `E = reE G` is the number of edges of `G` and `h` its edge expansion (`EdgeExpansionGe G h`).

## Main statements

* `TwoDesignTypical`: one sample of `T ≥ 34 (E/h) log (8n/(εδ))` random edges, with probability at least `1 − δ`.
* `TwoDesignBrickworkWindows`: `D`-dimensional grid of side `L`, `R ≥ 34 D² L + 26 log (2n/ε)` grid windows.
* `TwoDesignWeak`: two queries in the same direction, `T ≥ 18 (E/m) log (n/ε)` random edges of an `m`-edge-connected
  graph.
* `TwoDesignWeakTree`: two queries in the same direction, `T ≥ 18 (n − 1) log (n/ε)` random edges of a tree.
* `TwoDesignDiamSweeps`: maximum degree at most `q²`, `R ≥ diamSweepsC q (diam G + log (1/ε))` disjoint windows
  that fire every edge, in any order.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real
open ApproxDesign (IsStrongDesign circuitLaw randomEdgeLaw scheduleLaw)

open Classical in
/-- A sample of `T` uniformly random edges of an expander fails to be a strong 2-design with probability at most `δ`. -/
def TwoDesignTypical : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h ε δ : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    34 * ((reE G : ℝ) / h) * log (8 * n / (ε * δ)) ≤ T →
    (∑ S : Fin T → Edge n, schedWeight (reW G) S * if IsStrongDesign (circuitLaw q S) 2 ε then 0 else 1) ≤ δ

/-- `D`-dimensional grid with side `L`, `n = L^D` sites: windows that contain every grid edge (for example one period
of `2D` brickwork layers), with arbitrary gates between them. -/
def TwoDesignBrickworkWindows : Prop :=
  ∀ (L D q M R : ℕ) [NeZero q] (S : Fin M → Edge (L ^ D)) (ε : ℝ), 1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 →
    HasWindows S R (IsGridDWindow L D) →
    34 * (D : ℝ) ^ 2 * L + 26 * log (2 * (L : ℝ) ^ D / ε) ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- **Weak designs** (both queries in the same direction): random edges of an `m`-edge-connected graph. -/
def TwoDesignWeak : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 1 ≤ m → G.IsEdgeConnected m → 0 < ε → ε ≤ 1 →
    18 * ((reE G : ℝ) / m) * log (n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

/-- **Weak designs on trees**, in particular on paths and stars. -/
def TwoDesignWeakTree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → G.IsTree → 0 < ε → ε ≤ 1 →
    18 * ((n : ℝ) - 1) * log (n / ε) ≤ T →
    ∀ (Q₁ Q₂ : Query), Q₁.forward = Q₂.forward →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
        annAdvantage (q := q) (reW G) T Q₁ Q₂ x ≤ ε

/-! ## Paths and grids -/

/-! ## Bounded degree: the diameter -/

/-- The constant of `TwoDesignDiamSweeps`; it depends on `q` only. -/
def diamSweepsC (q : ℕ) : ℝ :=
  (log (mcLm q) + 2 * log (omegaDeg (mcLm q) (q ^ 2)) + (q : ℝ) ^ 2 + 1) /
      rhoW q (mcLm q) (q ^ 2) (omegaDeg (mcLm q) (q ^ 2)) +
    18 * ((q : ℝ) ^ 2 + 1)

/-- A schedule of gates on the edges of a connected graph of maximum degree at most `q²`, with `R` disjoint
consecutive windows that each fire every edge, in any order. -/
def TwoDesignDiamSweeps : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (L R : ℕ) (S : Fin L → Edge n),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
    (∀ i, G.Adj (S i).1.1 (S i).1.2) → HasWindows S R (CoversG G) →
    diamSweepsC q * (G.diam + log (1 / ε)) ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

end StrongDesign

end
