import Designs.Operational.Coherent.SiteProjections

/-!
# Second moments of locally invariant ensembles

Let `W = U ⊗ U` or `U ⊗ Ū` (`twoCopy c U`). For a locally invariant ensemble `ν` the second moments of the entries of `W` are
determined by the numbers `transfer ν c σ σ' = E tr (P_σ W P_σ' W†)`, where `P_σ = pairProj c σ`:
`E W_{XY} conj(W_{X'Y'}) = ∑_{σσ'} transfer ν c σ σ' / (d_σ d_σ') P_σ(X,X') P_σ'(Y,Y')` (`secondMoment_eq`).

For fixed `σ'` the numbers `transfer ν c σ σ' / d_σ'` are the outcome distribution of a parallel experiment: prepare
`P_σ' / d_σ'`, apply `W`, measure the `P_σ`. For fixed `σ` the same holds for the inverse of `U`. Hence they are `ε`-close to
their Haar values when `ν` is a strong design (`sum_abs_transfer_col_le`, `sum_abs_transfer_row_le`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace ApproxDesign

open StrongDesign hiding Experiment

variable {n q : ℕ}

/-- `E tr (P_σ W P_σ' W†)` for `W = twoCopy c U`. -/
def transfer (ν : Measure (UG (Reg n q))) (c : Bool) (σ σ' : Fin n → Bool) : ℝ :=
  ∫ U, ((pairProj (q := q) c σ).map (algebraMap ℝ ℂ) * twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) *
    (pairProj (q := q) c σ').map (algebraMap ℝ ℂ) * (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).trace.re ∂ν

variable {ν : Measure (UG (Reg n q))}

theorem transfer_nonneg (hq : 2 ≤ q) (c : Bool) (σ σ' : Fin n → Bool) : 0 ≤ transfer ν c σ σ' := by
  sorry

theorem sum_transfer_row [IsProbabilityMeasure ν] (c : Bool) (σ : Fin n → Bool) :
    ∑ σ', transfer ν c σ σ' = pairDim q c σ := by
  sorry

theorem sum_transfer_col [IsProbabilityMeasure ν] (c : Bool) (σ' : Fin n → Bool) :
    ∑ σ, transfer ν c σ σ' = pairDim q c σ' := by
  sorry

/-- **The second moments of a locally invariant ensemble.** -/
theorem secondMoment_eq [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (c : Bool)
    (X Y X' Y' : RegPair n q) :
    ∫ U, twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X Y * star (twoCopy c (U : Matrix (Reg n q) (Reg n q) ℂ) X' Y') ∂ν =
      ∑ σ, ∑ σ', ((transfer ν c σ σ' / (pairDim q c σ * pairDim q c σ') * pairProj c σ X X' * pairProj c σ' Y Y' : ℝ) : ℂ) := by
  sorry

/-- The first moments of `U ⊗ Ū` are those of Haar measure. -/
theorem firstMoment_eq_haar [IsProbabilityMeasure ν] (hq : 2 ≤ q) (hν : LocallyInvariant ν) (x y x' y' : Reg n q) :
    ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y') ∂ν =
      ∫ U : UG (Reg n q), (U : Matrix (Reg n q) (Reg n q) ℂ) x y * star ((U : Matrix (Reg n q) (Reg n q) ℂ) x' y')
        ∂haar (Reg n q) := by
  sorry

/-- Input `P_σ' / d_σ'`, two parallel queries `W`, measurement of the `P_σ`. -/
theorem sum_abs_transfer_col_le (hq : 2 ≤ q) {ε : ℝ} (h : IsStrongDesign ν 2 ε) (c : Bool) (σ' : Fin n → Bool) :
    ∑ σ, |transfer ν c σ σ' - transfer (haar (Reg n q)) c σ σ'| ≤ 2 * ε * pairDim q c σ' := by
  sorry

/-- The same for the inverse of `U`. -/
theorem sum_abs_transfer_row_le (hq : 2 ≤ q) {ε : ℝ} (h : IsStrongDesign ν 2 ε) (c : Bool) (σ : Fin n → Bool) :
    ∑ σ', |transfer ν c σ σ' - transfer (haar (Reg n q)) c σ σ'| ≤ 2 * ε * pairDim q c σ := by
  sorry

end ApproxDesign
