import Results.Definitions.Equivalence

/-!
# The usual additive error, and the round trip of an ensemble

* `DiamondLe ν t δ`: the diamond norm of `Φ_ν - Φ_Haar` is at most `δ`, where `Φ_ν` is the channel that applies `U^{⊗t}`
  for a random `U` from `ν` (`moment` in `Results/Definitions/Equivalence.lean`). Many papers call this the additive
  error of an approximate `t`-design.
* `roundTrip ν`: the law of `V⁻¹ U` for independent `U` and `V` from `ν`.

`DiamondLe` covers experiments that make their `t` queries to `U` in parallel. `IsWeakDesign`
(`Results/Definitions/DesignVariants.lean`) also allows adaptive experiments, so a bound on the diamond norm does not
give a weak design. The normalizations differ by a factor 2: the `ε` of `IsWeakDesign` is a total variation distance, `δ`
is a trace norm.

This file has definitions only.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (UG haar)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The trace norm `‖A‖₁`: the sum of the singular values, which are the square roots of the eigenvalues of `A†A`. -/
def traceNorm {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) : ℝ :=
  ∑ i, √((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- `‖Φ_ν - Φ_Haar‖_⋄ ≤ δ` for `t` parallel queries to `U`: for every reference system `R` and every state `X`, the
outputs of the `t`-copy channels differ by at most `δ` in trace norm. States suffice, because `Φ_ν - Φ_Haar` is a
difference of channels. -/
def DiamondLe (ν : Measure (UG ι)) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ),
    X.PosSemidef → X.trace = 1 → traceNorm (moment ν t X - moment (haar ι) t X) ≤ δ

/-- The law of `V⁻¹ U` for independent `U` and `V` from `ν`: first `U` acts, then the inverse of an independent copy. -/
def roundTrip (ν : Measure (UG ι)) : Measure (UG ι) := (ν.prod ν).map fun p => p.1⁻¹ * p.2

end ApproxDesign
