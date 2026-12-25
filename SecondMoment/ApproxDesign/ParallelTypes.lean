import ApproxDesign.AdditiveStatement
import ApproxDesign.Parallel

/-!
# Parallel queries of any types as an adaptive experiment

`exists_parallel_types` extends `exists_parallel` from `U^{⊗t}` to `queryPow w U`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign (Query)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every measurement after `t` parallel queries of types `w` is an experiment with `t` queries. -/
theorem exists_parallel_types [Nonempty ι] {t : ℕ} (w : Fin t → Query) {R Ω : Type} [Fintype R] [DecidableEq R]
    [Fintype Ω] (ρ : Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (M : Ω → Matrix ((Fin t → ι) × R) ((Fin t → ι) × R) ℂ) (hM : ∀ o, (M o).PosSemidef) (hM1 : ∑ o, M o = 1) :
    ∃ (x : Experiment ι t) (e : x.Outcome ≃ Ω), ∀ (U : Matrix ι ι ℂ) (o : x.Outcome),
      (x.M o * x.run U).trace =
        (M (e o) * ((queryPow w U ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (queryPow w U ⊗ₖ (1 : Matrix R R ℂ))ᴴ)).trace := by
  obtain ⟨x, e, -, h⟩ := exists_parallel_piTensor w ρ hρ hρ1 M hM hM1
  exact ⟨x, e, h⟩

end ApproxDesign
