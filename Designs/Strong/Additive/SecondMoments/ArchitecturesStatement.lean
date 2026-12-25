import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.ScheduleLawStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.GateCountDefsStatement
import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement
import Designs.Graphs.GridDStatement
import Designs.Model.TwoQueries.WeightStatement
import Designs.Model.MatchingStatement
import Designs.Model.AllToAllStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.ConstantsStatement
import Designs.Model.RandomEdgeStatement

/-!
# Strong 2-designs, architecture by architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is an audit surface; the proofs are in
`Architectures.lean`. Gates are independent Haar unitaries on `U(q²)`, `q ≥ 2`, on `n ≥ 2` sites, and
`0 < ε ≤ 1`. "Strong 2-design with error `ε`" means `ApproxDesign.IsStrongDesign ν 2 ε`
(`Designs/ApproxDesign/Statement.lean`): with two queries to any of `U, Uᵀ, U†, Ū`, a unitary drawn from `ν` is told
apart from a Haar random one with probability at most `1/2 + ε/2`. The measure `ν` is the law of the circuit
(`Designs/ApproxDesign/LawStatement.lean`, `Designs/ApproxDesign/ScheduleLawStatement.lean`): `circuitLaw q S` for a
fixed schedule `S`, `randomEdgeLaw q w T` for `T` independent edges with weights `w`, `scheduleLaw q X` for any other
random schedule `X`. The two statements about queries in the same direction bound the advantage of those experiments
only. `E = reE G` is the number of edges of `G` and `h` its edge expansion (`EdgeExpansionGe G h`).

## Main statements

* `TwoDesignRandomEdges`: `T ≥ 16 (E/h) (1 + log (h n/(2c))) + 18 (E/c) log (2n/ε)` uniformly random edges of `G`,
  where every cut has at least `c` edges. With `h = 2c/n` this is `8 n E/c + 18 (E/c) log (2n/ε)`.
* `TwoDesignAllToAll`: `T ≥ 17 n log (2n/ε)` gates on uniformly random pairs of sites.
* `TwoDesignStar`: `T ≥ 34 (n − 1) log (2n/ε)` uniformly random edges of a star.
* `TwoDesignTypical`: one sample of `T ≥ 34 (E/h) log (8n/(εδ))` random edges, with probability at least `1 − δ`.
* `TwoDesignBrickworkWindows`: `D`-dimensional grid of side `L`, `R ≥ 67 D² L + 26 log (2n/ε)` grid windows.
* `TwoDesignBrickwork`: the same for brickwork, at depth `T ≥ 2D (67 D² L + 26 log (2n/ε) + 1)`.
* `TwoDesignHypercube`: `R ≥ 24 (1 + log (n/2)) + 26 log (2n/ε)` hypercube blocks.
* `TwoDesignMatchings`: `R ≥ 136 log (2n/ε)` independent uniformly random matching layers.
* `TwoDesignWeak`: two queries in the same direction, `T ≥ 18 (E/m) log (n/ε)` random edges of an `m`-edge-connected
  graph.
* `TwoDesignWeakTree`: two queries in the same direction, `T ≥ 18 (n − 1) log (n/ε)` random edges of a tree.
* `TwoDesignPath`: `T ≥ 8 (n − 1)² + 18 (n − 1) log (2n/ε)` random edges of the path.
* `TwoDesignGridRandom`: `T ≥ 24 D² L E + 18 E log (2n/ε)` random edges of the `D`-dimensional grid of side `L`.
* `TwoDesignDiam`: maximum degree at most `q²`, `T ≥ (q² + 1) mcS(q) E (diam G + log (1/ε))` random edges.
* `TwoDesignDiamSweeps`: maximum degree at most `q²`, `R ≥ diamSweepsC q (diam G + log (1/ε))` disjoint windows
  that fire every edge, in any order.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real
open ApproxDesign (IsStrongDesign circuitLaw randomEdgeLaw scheduleLaw)

/-- Uniformly random edges of a graph with edge expansion at least `h` and at least `c` edges across every cut. For the
exact values `h n / (2c) ≥ 1`; the maximum with `1` is there because `h` and `c` may be any lower bounds. -/
def TwoDesignRandomEdges : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ) (c : ℕ) (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < h → EdgeExpansionGe G h → 1 ≤ c → G.IsEdgeConnected c → 0 < ε → ε ≤ 1 →
    16 * ((reE G : ℝ) / h) * (1 + log (max 1 (h * n / (2 * c)))) +
      18 * ((reE G : ℝ) / c) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def TwoDesignAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    17 * n * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (unifW n) T) 2 ε

/-- Uniformly random edges of a star. -/
def TwoDesignStar : Prop :=
  ∀ (n q : ℕ) [NeZero q] (c : Fin n) (ε : ℝ) (T : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    34 * ((n : ℝ) - 1) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW (starGraph c)) T) 2 ε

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
    67 * (D : ℝ) ^ 2 * L + 26 * log (2 * (L : ℝ) ^ D / ε) ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- `D`-dimensional brickwork in depth (number of layers `T`). -/
def TwoDesignBrickwork : Prop :=
  ∀ (L D q T M : ℕ) [NeZero q] (σ : ℕ → Fin D × Fin 2) (S : Fin M → Edge (L ^ D)) (ε : ℝ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → 0 < ε → ε ≤ 1 → IsBrickOrder D σ → List.ofFn S = brickwork L D T σ →
    2 * D * (67 * (D : ℝ) ^ 2 * L + 26 * log (2 * (L : ℝ) ^ D / ε) + 1) ≤ T →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- Hypercube on `n = 2^d` sites: independent blocks, each one layer per dimension in some (possibly random) order. -/
def TwoDesignHypercube : Prop :=
  ∀ (d q : ℕ) [NeZero q] (ε : ℝ) (Bs : List (RandomSchedule (2 ^ d))) (R : ℕ),
    1 ≤ d → 2 ≤ q → 0 < ε → ε ≤ 1 →
    R ≤ countBlocks (fun B => ∀ ω, B.prob ω ≠ 0 → ∃ σ : Equiv.Perm (Fin d), B.sched ω = hcBlock d σ) Bs →
    24 * (1 + log ((2 : ℝ) ^ d / 2)) + 26 * log (2 * (2 : ℝ) ^ d / ε) ≤ R →
    IsStrongDesign (scheduleLaw q (RandomSchedule.concat Bs)) 2 ε

/-- Independent uniformly random matching layers. -/
def TwoDesignMatchings : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (R : ℕ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    136 * log (2 * n / ε) ≤ R →
    IsStrongDesign (scheduleLaw q (matchingSchedule n R)) 2 ε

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

/-- Uniformly random edges of the path on `n` sites. -/
def TwoDesignPath : Prop :=
  ∀ (n q : ℕ) [NeZero q] [DecidableRel (SimpleGraph.pathGraph n).Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    8 * ((n : ℝ) - 1) ^ 2 + 18 * ((n : ℝ) - 1) * log (2 * n / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW (SimpleGraph.pathGraph n)) T) 2 ε

/-- Uniformly random edges of the `D`-dimensional grid of side `L` (`n = L^D` sites, `E` grid edges). -/
def TwoDesignGridRandom : Prop :=
  ∀ (L D q : ℕ) [NeZero q] (G : SimpleGraph (Fin (L ^ D))) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    1 ≤ D → 2 ≤ L → 2 ≤ q → (∀ x y, G.Adj x y ↔ gridDAdj L D x y) → 0 < ε → ε ≤ 1 →
    24 * (D : ℝ) ^ 2 * L * reE G + 18 * (reE G : ℝ) * log (2 * (L : ℝ) ^ D / ε) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

/-! ## Bounded degree: the diameter -/

/-- Uniformly random edges of a connected graph of maximum degree at most `q²`: `O(E (diam G + log (1/ε)))` gates,
with a constant that depends on `q` only. -/
def TwoDesignDiam : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ),
    2 ≤ q → 2 ≤ n → G.Connected → (∀ v, G.degree v ≤ q ^ 2) → 0 < ε → ε ≤ 1 →
    ((q : ℝ) ^ 2 + 1) * mcS q * ((reE G : ℝ) * (G.diam + log (1 / ε))) ≤ T →
    IsStrongDesign (randomEdgeLaw q (reW G) T) 2 ε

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
