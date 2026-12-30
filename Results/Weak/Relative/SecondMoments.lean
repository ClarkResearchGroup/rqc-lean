import Designs.Model.GraphWeightStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.Statement
import Designs.Model.TwoQueries.WindowStatement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Designs.Weak.Relative.SecondMoments.CriterionStatement
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw
import Results.Strong.Relative

/-!
# Weak 2-designs with relative error

Bob queries only `U`, twice, and every outcome has the right probability up to a factor `1 ± ε`.

* `RelativeCriterion`: independent random blocks of gates. The number of blocks needed is `log (n/ε)` divided by the
  crossing rate, up to a constant that depends on `q`. The crossing rate measures how likely a block is to have a gate
  across every cut.
* `RelativeConverse`: the number of blocks is at least of order the inverse of the crossing rate.
* `RelativeDesignFixedSchedule`: a fixed schedule on any graph with order `log (n/ε)` disjoint blocks of consecutive
  gates, each of which connects all sites.
* `RelativeDesignBrickwork1D`: one-dimensional brickwork in depth `log (n/ε) / log ((q² + 1)/(2q))` up to an additive
  constant.
* `RelativeDesignEdges`, `RelativeDesignTree`: uniformly random edges of an `m`-edge-connected graph, and of a tree.
-/

noncomputable section

namespace StrongDesign

open Classical in
/-- **Relative-error criterion**, `k = 2`. The crossing rate of a random block of gates is the largest `κ ∈ [0, 1]`
with this property: for any `j` disjoint nonempty sets of sites that do not cover all sites, the probability that no
gate of the block has exactly one end in one of the sets is at most `(1 − κ)^j`. It is `1` for a block that always
connects all sites.

If at least `R` of the independent blocks of `Bs` have crossing rate at least `κ > 0`, and `κ R ≥ log (2 n μ²/ε) +
((q+1)/(q-1))² log (5.4 q² n²/((q-1)² ε)) + 2 κ` with `μ = q²(q²+1)/2 - 1`, then the two-copy channel of the circuit
lies between `1 − ε` and `1 + ε` times that of Haar in the completely positive order. This is the same as a weak
2-design with relative error `ε` (`ApproxDesign.RelativeIffMomentOrder`). The other blocks are arbitrary. -/
def RelativeCriterion : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (κ ε : ℝ) (Bs : List (RandomSchedule n)) (R : ℕ),
    0 < κ → 0 < ε → ε ≤ 1 → R ≤ countBlocks (fun B => κ ≤ B.crossingRate) Bs →
    1 / κ * Real.log (2 * n * ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 1) / 2 - 1) ^ 2 / ε) +
      1 / κ * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 *
        Real.log (5.4 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / (((q : ℝ) - 1) ^ 2 * ε)) + 2 ≤ R →
    (RandomSchedule.concat Bs).MomentGe q (1 - ε) ∧ (RandomSchedule.concat Bs).MomentLe q (1 + ε)

/-- **Lower bound that matches `RelativeCriterion` up to a logarithm**, `k = 2`. If the two-copy channel of `R`
independent copies of the block `B` is at most `5/4` times that of Haar, then `R · crossingRate B ≥ 3/8`. So a weak
2-design with relative error at most `1/4` needs `R ≥ 3/(8 crossingRate B)` blocks, and no number of blocks is enough
if the crossing rate is `0`. -/
def RelativeConverse : Prop :=
  ∀ (n q : ℕ) [NeZero q], 2 ≤ q → 2 ≤ n → ∀ (B : RandomSchedule n) (R : ℕ),
    (RandomSchedule.concat (List.replicate R B)).MomentLe q (5 / 4) → 3 / 8 ≤ R * B.crossingRate

end StrongDesign

namespace StrongDesign

open Real
open StrongKDesign
open ApproxDesign (IsRelativeDesign circuitLaw scheduleLaw)

/-- **Connected windows, on every architecture.** A fixed schedule that contains
`R ≥ log (2n/ε) / log ((q+1)²/(4q))` disjoint blocks of consecutive gates, each of which connects all sites, is a weak
2-design with relative error `ε`. The gates between the blocks are arbitrary. For qubits `8.5 log (2n/ε)` blocks are
enough. -/
def RelativeDesignFixedSchedule : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    log (2 * n / ε) / log (((q : ℝ) + 1) ^ 2 / (4 * q)) ≤ R → IsRelativeDesign (circuitLaw q S) 2 ε

/-- **One-dimensional brickwork** in depth `(log n + log (1/ε)) / log ((q² + 1)/(2q)) + 30`, for either first layer `s`.
The coefficient of `log (n/ε)` cannot be improved: the lower bound for brickwork on an even number of sites,
`BlockEquilibration.BrickworkDepthLower` in `Misc/`, has the same one as `n → ∞`. -/
def RelativeDesignBrickwork1D : Prop :=
  ∀ (n q s T : ℕ) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    (log n + log (1 / ε)) / log (((q : ℝ) ^ 2 + 1) / (2 * q)) + 30 ≤ T →
    IsRelativeDesign (circuitLaw q (chainBrickwork n s T).get) 2 ε

/-- **Uniformly random edges of an `m`-edge-connected graph**, `m ≥ 1`, with `E` edges: `T ≥ 20 (E/m) log(16 q n²/ε)`
gates form a weak 2-design with relative error `ε ≤ 1`. The hypotheses `h0` and `h1` say that `reW G` is a probability
distribution, which holds as soon as `G` has an edge. -/
def RelativeDesignEdges : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) (ε : ℝ) (T : ℕ)
    (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
    2 ≤ q → 2 ≤ n → 1 ≤ m → G.IsEdgeConnected m → 0 < ε → ε ≤ 1 →
    20 * ((reE G : ℝ) / m) * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    IsRelativeDesign (scheduleLaw q (randomEdges (reW G) h0 h1 T)) 2 ε

/-- **Uniformly random edges of a tree**, for example a path or a star: `T ≥ 20 (n − 1) log(16 q n²/ε)` gates form a
weak 2-design with relative error `ε ≤ 1`. There is no condition on the degree. `h0` and `h1` are as in
`RelativeDesignEdges`. -/
def RelativeDesignTree : Prop :=
  ∀ (n q : ℕ) [NeZero q] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) (T : ℕ)
    (h0 : ∀ e, 0 ≤ reW G e) (h1 : ∑ e, reW G e = 1),
    2 ≤ q → 2 ≤ n → G.IsTree → 0 < ε → ε ≤ 1 →
    20 * ((n : ℝ) - 1) * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    IsRelativeDesign (scheduleLaw q (randomEdges (reW G) h0 h1 T)) 2 ε

end StrongDesign

end
