import Designs.Model.AllToAllStatement
import Designs.Model.GraphWeightStatement
import Designs.Model.MatchingStatement
import Designs.Weak.Relative.SecondMoments.CriterionStatement
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Weak 2-designs with relative error, architecture by architecture: statements

This file imports only Mathlib (through the Statement files it imports) and is an audit surface; the proofs are in
`Architectures.lean`. Gates are independent Haar unitaries on `U(q²)`, `q ≥ 2`, on `n ≥ 2` sites, and
`0 < ε ≤ 1`. The conclusion is always `ApproxDesign.IsRelativeDesign ν 2 ε` (`Results/Definitions/Designs.lean`) for
the law `ν` of the circuit, "2-design with relative error `ε`": every outcome of every experiment with two queries to
`U` has the same probability as for a Haar random `U`, up to a factor `1 ± ε`. The law of a fixed schedule `S` is
`circuitLaw q S`, and that of a random schedule `X` is `scheduleLaw q X`.

All statements here are corollaries of the relative-error criterion (`RelativeCriterion` in
`Results/Weak/Relative/SecondMoments.lean`). The statements on fixed schedules, random edges of a graph and trees are
in the same file.

## Main statements

* `RelativeDesignBlocks`: `R ≥ (10/κ) log (16 q n²/ε)` independent blocks of crossing rate at least `κ`.
* `RelativeDesignAllToAll`: `T ≥ 10 n log (16 q n²/ε)` gates on uniformly random pairs of sites.
* `RelativeDesignMatchings`: `T ≥ 20 log (16 q n²/ε)` independent random matchings of all sites.
* `RelativeDesignThinned`: `R ≥ (10/p) log (16 q n²/ε)` repetitions of a connected list of gates, when every gate is
  present independently with probability `p`.
-/

noncomputable section

namespace StrongDesign

open StrongKDesign Real
open ApproxDesign (IsRelativeDesign circuitLaw scheduleLaw)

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

/-- All-to-all: each gate acts on a uniformly random pair of sites. -/
def RelativeDesignAllToAll : Prop :=
  ∀ (n q : ℕ) [NeZero q] (ε : ℝ) (T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → 10 * n * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T →
    IsRelativeDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) 2 ε

/-! ## Random matchings -/

/-- `T` independent uniformly random maximum matchings of the `n` sites; one site is idle when `n` is odd. -/
def RelativeDesignMatchings : Prop :=
  ∀ (n q T : ℕ) [NeZero q] (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 →
    20 * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ T → IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) 2 ε

/-! ## Gates that are present at random -/

/-- `R` repetitions of a connected list of gates, when every gate is present independently with probability `p`. -/
def RelativeDesignThinned : Prop :=
  ∀ (n q R : ℕ) [NeZero q] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : List (Edge n)) (ε : ℝ),
    2 ≤ q → 2 ≤ n → 0 < p → IsWindow S → 0 < ε → ε ≤ 1 → 10 / p * log (16 * q * (n : ℝ) ^ 2 / ε) ≤ R →
    IsRelativeDesign (scheduleLaw q (RandomSchedule.concat (List.replicate R (thinned p h0 h1 S)))) 2 ε

end StrongDesign
