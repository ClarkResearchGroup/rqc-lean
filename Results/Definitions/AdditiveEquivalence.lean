import Results.Definitions.AdditiveError
import Results.Definitions.Laws

/-!
# Strong designs and additive error

The additive error is the largest diamond norm of `Φ_ν - Φ_Haar` over all choices of the types of the parallel queries
(`AdditiveLe` in `Results/Definitions/AdditiveError.lean`).

* `AdditiveOfStrong`: a strong `ε`-design has additive error at most `2ε`, for every number of queries. This includes
  the usual additive error, where every copy is `U`.
* `StrongIffAdditive`: the converse for two queries, if `ν` is invariant under products of single-site unitaries. Then
  adaptive queries gain nothing over parallel ones.
* `StrongIffAdditiveCircuit`: the same for every circuit of Haar-random gates in which every site is touched.

The factor 2 is the ratio of trace norm to total variation distance.

The converse needs all four types. The parallel experiment that replaces an adaptive one may use other types: `U` then
`U†` is replaced by `Uᵀ` and `U†` in parallel. Copies of `U` and `Ū` alone, as in the additive error of strong designs
in arXiv:2509.26310, do not suffice (not proved in Lean). For the gates `(1,2), (3,4), (2,3)` on four qubits, half the
largest diamond norm is `64/85` with `U` and `Ū` and `16/17` with all four types.

The proofs are in `Designs/ApproxDesign/Additive.lean`.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign (UG Reg Edge EveryTouched)

/-- A strong `ε`-design has additive error at most `2ε`. -/
def AdditiveOfStrong : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (UG ι)) (t : ℕ) (ε : ℝ),
    IsStrongDesign ν t ε → AdditiveLe ν t (2 * ε)

/-- For two queries and an ensemble that is invariant under products of single-site unitaries, `ν` is a strong
`ε`-design iff its additive error is at most `2ε`. So the best adaptive experiment is no better than the best parallel
one. -/
def StrongIffAdditive : Prop :=
  ∀ (n q : ℕ) (ν : Measure (UG (Reg n q))) [IsProbabilityMeasure ν] (ε : ℝ), 1 ≤ q → ProductInvariant ν →
    (IsStrongDesign ν 2 ε ↔ AdditiveLe ν 2 (2 * ε))

/-- A circuit of Haar-random gates in which every site is touched is a strong `ε`-approximate 2-design iff its additive
error is at most `2ε`. -/
def StrongIffAdditiveCircuit : Prop :=
  ∀ (n q L : ℕ) (S : Fin L → Edge n) (ε : ℝ), 1 ≤ q → EveryTouched S →
    (IsStrongDesign (circuitLaw q S) 2 ε ↔ AdditiveLe (circuitLaw q S) 2 (2 * ε))

end ApproxDesign
