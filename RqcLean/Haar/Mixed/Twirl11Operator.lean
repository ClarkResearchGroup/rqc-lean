import RqcLean.Haar.Mixed.Twirl11
import RqcLean.Haar.MatrixIntegral

/-!
# The `U ⊗ Ū` twirl as an operator, and spectators that drop out of a twirl

On `ℂ^ι ⊗ ℂ^ι` (`D = card ι ≥ 2`) the Haar twirl `T(M) = ∫ (U ⊗ Ū) M (U ⊗ Ū)† dU` projects onto
`span {1, eprOp}` (`eprOp = |I⟩⟩⟨⟨I|`, `RqcLean/Haar/Mixed/Twirl11.lean`):

  `T(M) = ((tr M − e/D) · 1 + (e − tr M/D) · eprOp) / (D² − 1)`,   `e = tr(eprOp M)`.

This is the trace formula `Rqc.integral_trace_mixed11` read through trace duality. Two values are recorded for the
two-site space `ι = A × C` with `card A = card C = q`: the EPR projector of the part `A`,
`Ω_A ⊗ 1 = q⁻¹ splitEprOp`, goes to `(q² + 1)⁻¹ · 1 + q²/(q² + 1) · q⁻² eprOp`, and the full EPR projector
`q⁻² eprOp` is fixed.

A spectator drops out of a twirl: if the integrand is `(a ⊗ b)(M ⊗ 1)(a ⊗ b)†` with `b` unitary, the entrywise
integral is `(∫ a M a†) ⊗ 1`, also after a relabelling of the index set (`mint_conj_submatrix_kron_one`).

## Main definitions

* `mixTwirl11 M`: the entrywise integral `∫ (U ⊗ Ū) M (U ⊗ Ū)† dU` over the Haar measure of `U(ι)`.

## Main results

* `mint_submatrix`, **`mint_conj_submatrix_kron_one`**: the spectator `b` drops out;
* **`mixTwirl11_eq`**: the formula above;
* `mixTwirl11_splitEprOp`, `mixTwirl11_eprOp`: the two values on `(Fin q × Fin q) × (Fin q × Fin q)`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open Rqc

/-! ## Spectators drop out of an entrywise integral -/

section Spectator

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {κ β ξ : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype ξ] [DecidableEq ξ]

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] [Fintype κ]
  [DecidableEq κ] [Fintype β] [DecidableEq β] [Fintype ξ] [DecidableEq ξ] in
/-- The entrywise integral commutes with a relabelling. -/
theorem mint_submatrix (Ψ : ξ ≃ κ) (F : Ω → Matrix κ κ ℂ) :
    mint μ (fun x => (F x).submatrix Ψ Ψ) = (mint μ F).submatrix Ψ Ψ := by
  ext a b
  simp only [mint, Matrix.of_apply, submatrix_apply]

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ]
  [DecidableEq ξ] [DecidableEq κ] in
/-- **A unitary spectator drops out of a twirl**: for `Ψ : ξ ≃ κ × β` and `b x` unitary,
`∫ (a ⊗ b)(M ⊗ 1)(a ⊗ b)† = (∫ a M a†) ⊗ 1`, all relabelled by `Ψ`. -/
theorem mint_conj_submatrix_kron_one (Ψ : ξ ≃ κ × β) (a : Ω → Matrix κ κ ℂ) (b : Ω → Matrix β β ℂ)
    (hb : ∀ x, b x * (b x)ᴴ = 1) (M : Matrix κ κ ℂ) :
    mint μ (fun x => ((a x ⊗ₖ b x).submatrix Ψ Ψ) * ((M ⊗ₖ (1 : Matrix β β ℂ)).submatrix Ψ Ψ) *
        ((a x ⊗ₖ b x).submatrix Ψ Ψ)ᴴ) =
      (mint μ (fun x => a x * M * (a x)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)).submatrix Ψ Ψ := by
  have h : ∀ x, ((a x ⊗ₖ b x).submatrix Ψ Ψ) * ((M ⊗ₖ (1 : Matrix β β ℂ)).submatrix Ψ Ψ) *
      ((a x ⊗ₖ b x).submatrix Ψ Ψ)ᴴ = ((a x * M * (a x)ᴴ) ⊗ₖ (1 : Matrix β β ℂ)).submatrix Ψ Ψ := fun x => by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hb]
  simp_rw [h]
  rw [mint_submatrix, mint_kronecker_one]

end Spectator

/-! ## The `U ⊗ Ū` twirl -/

section Twirl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Haar twirl `∫ (U ⊗ Ū) M (U ⊗ Ū)† dU` of an operator `M` on `ℂ^ι ⊗ ℂ^ι`. -/
def mixTwirl11 (M : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  mint (haarι ι) fun U : UGι ι => ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) * M *
    ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star)ᴴ

/-- **The `U ⊗ Ū` twirl projects onto `span {1, eprOp}`**: for `D = card ι ≥ 2`,
`T(M) = ((tr M − e/D) · 1 + (e − tr M/D) · eprOp)/(D² − 1)`, `e = tr(eprOp M)`. -/
theorem mixTwirl11_eq (hd : 2 ≤ Fintype.card ι) (M : Matrix (ι × ι) (ι × ι) ℂ) :
    mixTwirl11 M =
      (((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ * (M.trace - (eprOp ι * M).trace / (Fintype.card ι : ℂ))) • 1 +
        (((Fintype.card ι : ℂ) ^ 2 - 1)⁻¹ * ((eprOp ι * M).trace - M.trace / (Fintype.card ι : ℂ))) •
          eprOp ι := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro N
  have hc := continuous_kron_conj_conj (ι := ι) M
  rw [mixTwirl11, mint_mul_left N hc, trace_mint (continuous_const.matrix_mul hc),
    integral_trace_mixed11 hd N M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The trace of `eprOp` is the dimension. -/
theorem trace_eprOp : (eprOp ι).trace = (Fintype.card ι : ℂ) := by
  simp [Matrix.trace, eprOp_apply, Fintype.sum_prod_type, Finset.sum_ite_eq]

end Twirl

/-! ## The two values on two sites -/

section TwoSite

variable {q : ℕ}

theorem card_fin_prod_fin : Fintype.card (Fin q × Fin q) = q ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- **The twirl of the EPR projector of one of two sites**: `T(q⁻¹ splitEprOp) = (q² + 1)⁻¹ · 1 +
q²/(q² + 1) · (q⁻² eprOp)`, i.e. `Ω_x ⊗ 1_y ↦ c₋ 1 + c₊ Ω_{xy}`. -/
theorem mixTwirl11_splitEprOp (hq : 2 ≤ q) :
    mixTwirl11 ((q : ℂ)⁻¹ • splitEprOp (Equiv.refl (Fin q × Fin q))) =
      ((q : ℂ) ^ 2 + 1)⁻¹ • (1 : Matrix ((Fin q × Fin q) × (Fin q × Fin q)) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ) +
        ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • (((q : ℂ) ^ 2)⁻¹ • eprOp (Fin q × Fin q)) := by
  have hd : 2 ≤ Fintype.card (Fin q × Fin q) := by
    rw [card_fin_prod_fin]; nlinarith
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq1 : (q : ℂ) ^ 2 + 1 ≠ 0 := by
    have : ((q ^ 2 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show q ^ 2 + 1 ≠ 0 by omega)
    exact_mod_cast this
  have hq2 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    have h' : q ^ 2 = 1 := by exact_mod_cast (show (q : ℂ) ^ 2 = 1 by linear_combination h)
    nlinarith
  have ht : (splitEprOp (Equiv.refl (Fin q × Fin q))).trace = (q : ℂ) * (q : ℂ) ^ 2 := by
    rw [trace_splitEprOp, Fintype.card_fin]
  have he : (eprOp (Fin q × Fin q) * splitEprOp (Equiv.refl (Fin q × Fin q))).trace = (q : ℂ) ^ 2 * (q : ℂ) := by
    rw [trace_mul_comm, trace_splitEprOp_mul_eprOp, Fintype.card_fin]
  rw [mixTwirl11_eq hd, Matrix.mul_smul, trace_smul, trace_smul, ht, he, card_fin_prod_fin, smul_eq_mul,
    smul_eq_mul, smul_smul]
  push_cast
  rw [show ((q : ℂ) ^ 2) ^ 2 - 1 = ((q : ℂ) ^ 2 - 1) * ((q : ℂ) ^ 2 + 1) by ring]
  congr 2
  · field_simp
  · field_simp

/-- **The full EPR projector of two sites is fixed**: `T(q⁻² eprOp) = q⁻² eprOp`. -/
theorem mixTwirl11_eprOp (hq : 2 ≤ q) :
    mixTwirl11 (((q : ℂ) ^ 2)⁻¹ • eprOp (Fin q × Fin q)) = ((q : ℂ) ^ 2)⁻¹ • eprOp (Fin q × Fin q) := by
  have hd : 2 ≤ Fintype.card (Fin q × Fin q) := by
    rw [card_fin_prod_fin]; nlinarith
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq1 : (q : ℂ) ^ 2 + 1 ≠ 0 := by
    have : ((q ^ 2 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show q ^ 2 + 1 ≠ 0 by omega)
    exact_mod_cast this
  have hq2 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    have h' : q ^ 2 = 1 := by exact_mod_cast (show (q : ℂ) ^ 2 = 1 by linear_combination h)
    nlinarith
  rw [mixTwirl11_eq hd, Matrix.mul_smul, trace_smul, trace_smul, eprOp_mul_eprOp, trace_smul, trace_eprOp,
    card_fin_prod_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  push_cast
  rw [show ((q : ℂ) ^ 2) ^ 2 - 1 = ((q : ℂ) ^ 2 - 1) * ((q : ℂ) ^ 2 + 1) by ring]
  have h1 : (((q : ℂ) ^ 2 - 1) * ((q : ℂ) ^ 2 + 1))⁻¹ * (((q : ℂ) ^ 2)⁻¹ * (q : ℂ) ^ 2 -
      ((q : ℂ) ^ 2)⁻¹ * ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) / (q : ℂ) ^ 2) = 0 := by
    field_simp
    ring
  have h2 : (((q : ℂ) ^ 2 - 1) * ((q : ℂ) ^ 2 + 1))⁻¹ * (((q : ℂ) ^ 2)⁻¹ * ((q : ℂ) ^ 2 * (q : ℂ) ^ 2) -
      ((q : ℂ) ^ 2)⁻¹ * (q : ℂ) ^ 2 / (q : ℂ) ^ 2) = ((q : ℂ) ^ 2)⁻¹ := by
    field_simp
    ring
  rw [h1, h2, zero_smul, zero_add]

end TwoSite

end StrongKDesign

end
