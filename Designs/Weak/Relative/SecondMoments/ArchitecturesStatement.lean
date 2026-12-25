import Designs.ApproxDesign.LawStatement
import Designs.ApproxDesign.ScheduleLawStatement
import Designs.Weak.Relative.SecondMoments.CriterionStatement
import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement

/-!
# Weak 2-designs with relative error, architecture by architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is an audit surface; the proofs are in
`Architectures.lean`. Gates are independent Haar unitaries on `U(q²)`, `q ≥ 2`, on `n ≥ 2` sites, and
`0 < ε ≤ 1`. The conclusion is always `ApproxDesign.IsRelativeDesign ν 2 ε` (`Designs/ApproxDesign/Statement.lean`) for
the law `ν` of the circuit, "2-design with relative error `ε`": every outcome of every experiment with two queries to
`U` has the same probability as for a Haar random `U`, up to a factor `1 ± ε`. The law of a fixed schedule `S` is
`circuitLaw q S`, and that of a random schedule `X` is `scheduleLaw q X`.

`RelativeDesignFixedSchedule` is the theorem `DesignCorollary` of
`Designs/TwoCopies/ConnectedBlocks/CircuitDesignStatement.lean` for the circuits of
`Designs/Model/TwoQueries/Statement.lean`. The others are corollaries of the relative-error criterion
(`RelativeCriterion` in `Designs/Weak/Relative/SecondMoments/CriterionStatement.lean`).

## Main statements

* `RelativeDesignFixedSchedule`: a fixed schedule, for example brickwork, with
  `R ≥ (2/log ((q+1)²/(4q))) (log n + log (1/ε))` disjoint connected windows, on any graph.
* `RelativeDesignBlocks`: `R ≥ (10/κ) log (16 q n²/ε)` independent blocks of crossing rate at least `κ`.
* `RelativeDesignEdges`: `T ≥ 20 (E/m) log (16 q n²/ε)` uniformly random edges of an `m`-edge-connected graph with `E`
  edges.
* `RelativeDesignTree`: `T ≥ 20 (n - 1) log (16 q n²/ε)` uniformly random edges of a tree.
* `RelativeDesignAllToAll`: `T ≥ 10 n log (16 q n²/ε)` gates on uniformly random pairs of sites.
* `RelativeDesignThinned`: `R ≥ (10/p) log (16 q n²/ε)` repetitions of a connected list of gates, when every gate is
  present independently with probability `p`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real
open ApproxDesign (IsRelativeDesign circuitLaw scheduleLaw)

/-! ## Fixed schedules -/

/-- **Connected windows, on every architecture.** A fixed schedule that contains
`R ≥ (2/log ((q+1)²/(4q))) (log n + log (1/ε))` disjoint blocks of consecutive gates, each of which connects all sites,
is a weak 2-design with relative error `ε`. The gates between the blocks are arbitrary. -/
def RelativeDesignFixedSchedule : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    2 / log (((q : ℝ) + 1) ^ 2 / (4 * q)) * (log n + log (1 / ε)) ≤ R → IsRelativeDesign (circuitLaw q S) 2 ε

/-! ## Random schedules -/

/-- `T` independent gates, each on a random edge with law `w`. -/
def randomEdges {n : ℕ} (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) (T : ℕ) : RandomSchedule n :=
  RandomSchedule.concat (List.replicate T (edgeBlock w h0 h1))

open Classical in
/-- **Independent blocks**: the relative-error criterion with one logarithm and the same constants for every `q`. The
other blocks of `Bs` are arbitrary. -/
def RelativeDesignBlocks : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (κ ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < κ → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => κ ≤ B.crossingRate) Bs →
    10 / κ * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ R → IsRelativeDesign (scheduleLaw q (RandomSchedule.concat Bs)) 2 ε

/-! ## Random edges -/

/-- Uniformly random edges of an `m`-edge-connected graph. The hypotheses `h0` and `h1` say that `reW G` is a
probability distribution, which holds as soon as `G` has an edge. -/
def RelativeDesignEdges : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) (ε : ℝ) (T : ℕ)
    (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
    2 ≤ q → 2 ≤ n → 1 ≤ m → G.IsEdgeConnected m → 0 < ε → ε ≤ 1 →
    20 * ((reE G : ℝ) / m) * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    IsRelativeDesign (scheduleLaw q (randomEdges (reW G) h0 h1 T)) 2 ε

/-- Uniformly random edges of a tree, in particular of a path or a star. -/
def RelativeDesignTree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ)
    (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
    2 ≤ q → 2 ≤ n → G.IsTree → 0 < ε → ε ≤ 1 →
    20 * ((n : ℝ) - 1) * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    IsRelativeDesign (scheduleLaw q (randomEdges (reW G) h0 h1 T)) 2 ε

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def RelativeDesignAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → 10 * n * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    IsRelativeDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) 2 ε

/-! ## Gates that are present at random -/

/-- `R` repetitions of a connected list of gates, when every gate is present independently with probability `p`. -/
def RelativeDesignThinned : Prop :=
  ∀ (n q R : ℕ) [NeZero q] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : List (Edge n)) (ε : ℝ),
    2 ≤ q → 2 ≤ n → 0 < p → IsWindow S → 0 < ε → ε ≤ 1 → 10 / p * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ R →
    IsRelativeDesign (scheduleLaw q (RandomSchedule.concat (List.replicate R (thinned p h0 h1 S)))) 2 ε

end StrongDesign
