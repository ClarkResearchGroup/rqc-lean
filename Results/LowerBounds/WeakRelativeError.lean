import Designs.Model.AllToAllStatement
import Designs.Model.MatchingStatement
import Designs.Model.TwoQueries.CriteriaStatement
import Designs.Model.TwoQueries.LightConeStatement
import Designs.Model.TwoQueries.Statement
import Designs.Weak.Relative.SecondMoments.ArchitecturesStatement
import Results.Definitions.Designs
import Results.Definitions.Laws
import Results.Definitions.ScheduleLaw

/-!
# Weak designs with relative error need depth `log (n/ε) / log ((q² + 1)/2)`

Lower bounds for weak `k`-designs with relative error `ε`, for every `k ≥ 2`. They have both terms `log n` and
`log (1/ε)`, with the same constant.

* `RelativeGatesLowerSharp`: the expected number of gates of a fixed or random circuit in which every site has a gate.
* `RelativeDepthLowerSharp`: the depth; `log (n/ε) / log ((q² + 1)/2)` layers up to an additive constant, for qubits
  `1.09 log (n/ε)`. `RelativeDepthLowerCircuit` and `RelativeDepthLowerMatchings` are the cases of a fixed circuit and
  of random perfect matchings.
* `RelativeDesignPairsLower`, `RelativeDesignPairsLowerCount`: uniformly random pairs of sites. The number of gates is
  at least `(q² + 1)/(2 (q² − 1)) n log (n/ε)` to leading order, for qubits `0.833 n log (n/ε)`. For `k = 2` this is
  sharp: every larger constant is enough for large `n` (`RelativeDesignPairsSharp`,
  `Misc/Designs/Sharpenings/PairsRelative/Statement.lean`).

All statements assume `ρ^n ≤ ε ≤ 1` with `ρ² = 1 − ((q − 1)/(q + 1))⁴`. This excludes only errors that are exponentially
small in `n`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsRelativeDesign scheduleLaw circuitLaw)

/-- **Every circuit, number of gates.** Let the circuit with the random schedule `X` be a weak `k`-design, `k ≥ 2`, with
relative error `ε`. Assume that every site has a gate and that `ρ^n ≤ ε ≤ 1`, where `ρ² = 1 − ((q − 1)/(q + 1))⁴`. If
`m` is the expected number of gates, then `((q − 1)/(q + 1)) n (2/(q² + 1))^(2m/n) ≤ 3 ε`. -/
def RelativeGatesLowerSharp : Prop :=
  ∀ (n q k : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k →
    (∀ ω, X.prob ω ≠ 0 → EveryTouched (X.sched ω).get) → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q X) k ε →
      ((q : ℝ) - 1) / (q + 1) * n * (2 / ((q : ℝ) ^ 2 + 1)) ^ (2 * X.mean (fun S => (S.length : ℝ)) / n) ≤ 3 * ε

/-- **Every circuit, depth.** Let the circuit with the random schedule `X` consist of `T` layers of disjoint gates, and
let it be a weak `k`-design, `k ≥ 2`, with relative error `ε`. Assume that every site has a gate and that
`ρ^n ≤ ε ≤ 1`, where `ρ² = 1 − ((q − 1)/(q + 1))⁴`. Then
`T ≥ (log (n/ε) − log (3 (q + 1)/(q − 1))) / log ((q² + 1)/2)`. For qubits this is `1.09 log (n/ε) − 2.4`. -/
def RelativeDepthLowerSharp : Prop :=
  ∀ (n q k T : ℕ) (X : RandomSchedule n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k →
    (∀ ω, X.prob ω ≠ 0 → EveryTouched (X.sched ω).get ∧ IsLayered (X.sched ω).get T) → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q X) k ε →
      (Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) / Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ T

/-- **Fixed circuits**: `RelativeDepthLowerSharp` for a schedule `S` that is fixed in advance, for example brickwork in
any dimension. -/
def RelativeDepthLowerCircuit : Prop :=
  ∀ (n q k L T : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 1 ≤ n → 2 ≤ k → EveryTouched S → IsLayered S T → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (circuitLaw q S) k ε →
      (Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) / Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ T

/-- **Random perfect matchings**: `RelativeDepthLowerSharp` for `T ≥ 1` independent uniformly random perfect matchings
of an even number `n` of sites. -/
def RelativeDepthLowerMatchings : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ), 2 ≤ q → 1 ≤ n → Even n → 2 ≤ k → 1 ≤ T → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q (matchingSchedule n T)) k ε →
      (Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) / Real.log (((q : ℝ) ^ 2 + 1) / 2) ≤ T

/-- **Uniformly random pairs of sites.** If `T` independent gates on uniformly random pairs of `n ≥ 8 q` sites form a
weak `k`-design, `k ≥ 2`, with relative error `ε`, and `ρ^n ≤ ε ≤ 1` with `ρ² = 1 − ((q − 1)/(q + 1))⁴`, then
`((q − 1)/(q + 1)) n (1 − G/n)^T ≤ 3 ε` with `G = 2 (q² − 1)/(q² + 1)`. -/
def RelativeDesignPairsLower : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    2 ≤ q → 8 * q ≤ n → 2 ≤ k → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) k ε →
      ((q : ℝ) - 1) / (q + 1) * n * (1 - 2 * ((q : ℝ) ^ 2 - 1) / (((q : ℝ) ^ 2 + 1) * n)) ^ T ≤ 3 * ε

/-- **Uniformly random pairs of sites, number of gates.** Under the hypotheses of `RelativeDesignPairsLower`,
`T ≥ ((q² + 1)/(2 (q² − 1)) n − 1) (log (n/ε) − log (3 (q + 1)/(q − 1)))`. The leading term for qubits is
`(5/6) n log (n/ε)`. -/
def RelativeDesignPairsLowerCount : Prop :=
  ∀ (n q k T : ℕ) (ε : ℝ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1),
    2 ≤ q → 8 * q ≤ n → 2 ≤ k → ε ≤ 1 →
    Real.sqrt (1 - (((q : ℝ) - 1) / (q + 1)) ^ 4) ^ n ≤ ε →
    IsRelativeDesign (scheduleLaw q (randomEdges (unifW n) h0 h1 T)) k ε →
      (((q : ℝ) ^ 2 + 1) / (2 * ((q : ℝ) ^ 2 - 1)) * n - 1) *
        (Real.log (n / ε) - Real.log (3 * ((q : ℝ) + 1) / ((q : ℝ) - 1))) ≤ T

end StrongKDesign

end
