import ApproxDesign.Basic

/-!
# Parallel queries as an adaptive experiment

`exists_parallel`: Bob can apply `U^{⊗t} ⊗ 1` to any state on `t` copies and a reference and then measure, with `t`
queries to `U` one after the other. He keeps the copies in his memory and swaps them into the black box one by one.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every measurement on `(U^{⊗t} ⊗ 1) ρ (U^{⊗t} ⊗ 1)†` is an experiment with `t` queries to `U`. -/
theorem exists_parallel [Nonempty ι] (t : ℕ) {R Ω : Type} [Fintype R] [DecidableEq R] [Fintype Ω]
    (ρ : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Ω → Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hM : ∀ o, (M o).PosSemidef) (hM1 : ∑ o, M o = 1) :
    ∃ (x : Experiment ι t) (e : x.Outcome ≃ Ω), x.Forward ∧ ∀ (U : Matrix ι ι ℂ) (o : x.Outcome),
      (x.M o * x.run U).trace =
        (M (e o) * ((tensorPow t U ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (tensorPow t U ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace := by
  sorry

end ApproxDesign
