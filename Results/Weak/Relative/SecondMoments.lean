import Designs.Model.GraphWeightStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Designs.Weak.Relative.SecondMoments.CriterionStatement
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Weak 2-designs with relative error

Bob queries only `U`, twice, and every outcome has the right probability up to a factor `1 ± ε`.

* `RelativeCriterion`: independent random blocks, in terms of their crossing rate. The statement bounds the
  second-moment operator from both sides.
* `RelativeConverse`: the number of blocks is at least of order the inverse of the crossing rate.
* `RelativeDesignFixedSchedule`: a fixed schedule on any graph with order `log (n/ε)` disjoint connected windows.
* `RelativeDesignEdges`, `RelativeDesignTree`: uniformly random edges of an `m`-edge-connected graph, and of a tree.
-/

noncomputable section

namespace StrongDesign

open Classical in
/-- **Relative-error criterion.** If `R` of the independent blocks of `Bs` have crossing rate at least `κ`, and
`κ R ≥ log (2 n μ²/ε) + ((q+1)/(q-1))² log (5.4 q² n²/((q-1)² ε)) + 2 κ` with `μ = q²(q²+1)/2 - 1`, then the circuit is
a 2-design with relative error `ε`. The other blocks are arbitrary. -/
def RelativeCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (κ ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < κ → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => κ ≤ B.crossingRate) Bs →
    1 / κ * Real.log (2 * n * ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2 - 1) ^ 2 / ε) +
      1 / κ * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 *
        Real.log (5.4 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (((q : ℝ) - 1) ^ 2 * ε)) + 2 ≤ R →
    (RandomSchedule.concat Bs).MomentGe q (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe q (1 + ε)

/-- **Converse.** If `R` independent copies of `B` satisfy the upper bound with error `1/4`, then
`R ≥ 1/(8 crossingRate B)`. -/
def RelativeConverse : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (B : RandomSchedule n) (R : ℕ),
    (RandomSchedule.concat (List.replicate R B)).MomentLe q (5 / 4) → 1 / 8 ≤ R * B.crossingRate

end StrongDesign

namespace StrongDesign

open Real
open StrongKDesign
open ApproxDesign (IsRelativeDesign circuitLaw scheduleLaw)

/-- **Connected windows, on every architecture.** A fixed schedule that contains
`R ≥ (2/log ((q+1)²/(4q))) (log n + log (1/ε))` disjoint blocks of consecutive gates, each of which connects all sites,
is a weak 2-design with relative error `ε`. The gates between the blocks are arbitrary. -/
def RelativeDesignFixedSchedule : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    2 / log (((q : ℝ) + 1) ^ 2 / (4 * q)) * (log n + log (1 / ε)) ≤ R → IsRelativeDesign (circuitLaw q S) 2 ε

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

end StrongDesign

end
