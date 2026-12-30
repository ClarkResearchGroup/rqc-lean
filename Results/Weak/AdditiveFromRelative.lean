import Results.Definitions.AdditiveError
import Results.Definitions.Laws

/-!
# Additive error `ε` takes at most half the depth of relative error `ε²`

* `AdditiveOfRelativeRoundTrip`: relative error `ε²` of the *round trip*, which applies `U` and then the inverse of an
  independent copy, gives additive error `ε` of `ν`.
* `AdditiveOfRelativeCircuit`: the same for a circuit. Its round trip is the circuit followed by independent gates on the
  same pairs of sites in reverse order.
* `AdditiveOfRelativeDepth`: for gates on independent random pairs of sites, relative error `ε²` after at most `2T`
  gates gives additive error `ε` after `T` gates. So additive error `ε` takes at most half as many gates as relative
  error `ε²`, rounded up.

**Which queries.** Additive error means here the diamond norm between the `t`-copy channels (`DiamondLe`). It covers
experiments that make all `t` queries to `U` in parallel. `IsWeakDesign` also allows adaptive experiments, so the results
here do not give weak designs in that sense.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign (UG Edge rev)

/-- Additive error from the relative error of the round trip. If the round trip has relative error `ε²`, then the diamond
norm of `Φ_ν - Φ_Haar`, for `t` parallel queries to `U`, is at most `ε`. -/
def AdditiveOfRelativeRoundTrip : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) [IsProbabilityMeasure ν] (t : ℕ) (ε : ℝ),
    0 ≤ ε → IsRelativeDesign (roundTrip ν) t (ε ^ 2) →
    DiamondLe ν (fun _ : Fin t => .fwd) ε

/-- Additive error from relative error, fixed schedules. If the circuit with schedule `S` followed by the reversed
schedule, all gates being independent, has relative error `ε²`, then the circuit `S` has additive error at most `ε` for
`t` parallel queries to `U`. -/
def AdditiveOfRelativeCircuit : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (t : ℕ) (ε : ℝ), 1 ≤ q → 0 ≤ ε →
    IsRelativeDesign (circuitLaw q (Fin.append S (rev S))) t (ε ^ 2) →
    DiamondLe (circuitLaw q S) (fun _ : Fin t => .fwd) ε

/-- Additive error from relative error, gates on independent random pairs of sites. If `T'` gates give relative error
`ε²`, then every `T ≥ T'/2` gates give additive error at most `ε` for `t` parallel queries to `U`. -/
def AdditiveOfRelativeDepth : Prop :=
  ∀ (n q : ℕ) (w : Edge n → ℝ) (T T' t : ℕ) (ε : ℝ), 1 ≤ q → (∀ e, 0 ≤ w e) → ∑ e, w e = 1 → 0 ≤ ε →
    T' ≤ 2 * T → IsRelativeDesign (randomEdgeLaw q w T') t (ε ^ 2) →
    DiamondLe (randomEdgeLaw q w T) (fun _ : Fin t => .fwd) ε

end ApproxDesign
