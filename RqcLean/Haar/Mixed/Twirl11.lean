import RqcLean.Haar.Twirl2Operator
import RqcLean.Haar.Mixed.Commutant
import RqcLean.Matrix.PartialTrace
import RqcLean.Channel.Dilation

/-!
# The Haar twirl of `U ⊗ Ū` against an observable

On `ℂ^ι ⊗ ℂ^ι` (`card ι = D ≥ 2`) let `eprOp` be the unnormalized projector `|I⟩⟩⟨⟨I|` onto the maximally entangled
vector, `eprOp (a, b) (c, d) = [a = b] [c = d]` (so `eprOp / D` is the normalized EPR projector). For every
observable `M` and every operator `τ` on `ℂ^ι ⊗ ℂ^ι`,

  `∫ tr(M (U ⊗ Ū) τ (U ⊗ Ū)†) dU
     = ((tr τ − tr(eprOp τ)/D) tr M + (tr(eprOp τ) − tr τ/D) tr(M eprOp)) / (D² − 1)`.

The proof is the partial transpose `ptrans` on the second factor: it carries `(U ⊗ Ū) τ (U ⊗ Ū)†` to
`(U ⊗ U) τ^Γ (U ⊗ U)†`, preserves `tr(X Y)` for pairs `X^Γ, Y^Γ`, and maps `swapOp` to `eprOp`; the degree-two twirl
`twirl2_operatorι` then gives the integral. The version with a reference system `β` (observable `M ⊗ 1_β`) follows
by the partial trace over `β`.

This is the computation behind Eisert's Lemma 5.2 (`Notes/strong_designs_lattice_rewrite.pdf`, eq. (5.6)): if `τ`
has no weight on the EPR vector, the Haar average of the weight of `M` is `tr τ (tr M − tr(M eprOp)/D)/(D² − 1)`.

## Main definitions

* `eprOp`: the unnormalized EPR projector `|I⟩⟩⟨⟨I|` on `ℂ^ι ⊗ ℂ^ι`.

## Main results

* `ptrans_swapOp`, `ptrans_one`, `trace_ptrans`, `trace_ptrans_mul_ptrans`;
* `eprOp_mul_eprOp` (`eprOp² = D eprOp`), `conjTranspose_eprOp`, `posSemidef_eprOp`;
* `ptrans_kron_conj`: `(U ⊗ Ū) τ (U ⊗ Ū)†` has partial transpose `(U ⊗ U) τ^Γ (U ⊗ U)†`;
* **`integral_trace_mixed11`**: the formula above;
* **`integral_trace_mixed11_kron`**: the same with a reference, `tr((M ⊗ 1)((U ⊗ Ū) ⊗ 1) σ (…)†)`, with `tr σ` and
  `tr((eprOp ⊗ 1) σ)` in place of `tr τ` and `tr(eprOp τ)`;
* `splitPair`, `splitEprOp` (for a bipartition `e : ι ≃ A × C`, `splitEprOp e / card A = Ω_A ⊗ 1`),
  `eprOp_eq_submatrix`, `splitEprOp_mul_self`, `posSemidef_splitEprOp`, `trace_splitEprOp`,
  `trace_splitEprOp_mul_eprOp`;
* **`integral_re_trace_splitEprOp`**: `∫ re tr((Ω_A ⊗ 1)((U ⊗ Ū) ⊗ 1) σ (…)†) dU
  = (c² − 1)/(D² − 1) re tr σ + (D − c²/D)/(D² − 1) re tr((eprOp ⊗ 1) σ)`, `c = card C`, `D = card ι`;
* **`integral_re_trace_splitEprOp_le`**: for `σ ⪰ 0` this is at most `re tr σ/(card A)² + re tr((Ω ⊗ 1) σ)`,
  `Ω = eprOp/D` (Eisert's (5.6), with the weight of the global EPR state kept).
-/

open MeasureTheory Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace Rqc

open Rqc.Weingarten (ptrans ptrans_apply ptrans_ptrans ptrans_kron_mul_mul_kron)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The EPR operator and the partial transpose -/

section Epr

variable (ι) in
/-- The unnormalized EPR projector `|I⟩⟩⟨⟨I|` on `ℂ^ι ⊗ ℂ^ι`: `eprOp (a, b) (c, d) = [a = b] [c = d]`. -/
def eprOp : Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun x y => if x.1 = x.2 ∧ y.1 = y.2 then 1 else 0

omit [Fintype ι] in
theorem eprOp_apply (a b c d : ι) : eprOp ι (a, b) (c, d) = if a = b ∧ c = d then 1 else 0 := rfl

omit [Fintype ι] in
theorem ptrans_swapOp : ptrans (swapOp : Matrix (ι × ι) (ι × ι) ℂ) = eprOp ι := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [ptrans_apply, swapOp, of_apply, eprOp_apply]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2, eq_comm]

omit [Fintype ι] in
theorem ptrans_one : ptrans (1 : Matrix (ι × ι) (ι × ι) ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [ptrans_apply, one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2, eq_comm]

omit [Fintype ι] in
theorem ptrans_eprOp : ptrans (eprOp ι) = swapOp := by
  rw [← ptrans_swapOp, ptrans_ptrans]

omit [DecidableEq ι] in
theorem trace_ptrans (X : Matrix (ι × ι) (ι × ι) ℂ) : (ptrans X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, ptrans_apply]

omit [DecidableEq ι] in
theorem trace_ptrans_mul_ptrans (X Y : Matrix (ι × ι) (ι × ι) ℂ) :
    (ptrans X * ptrans Y).trace = (X * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (ι × ι) × (ι × ι) ≃ (ι × ι) × (ι × ι) :=
    { toFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem trace_swapOp_mul_ptrans (X : Matrix (ι × ι) (ι × ι) ℂ) :
    ((swapOp : Matrix (ι × ι) (ι × ι) ℂ) * ptrans X).trace = (eprOp ι * X).trace := by
  rw [← ptrans_eprOp, trace_ptrans_mul_ptrans]

theorem trace_ptrans_mul_swapOp (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (ptrans X * (swapOp : Matrix (ι × ι) (ι × ι) ℂ)).trace = (X * eprOp ι).trace := by
  rw [← ptrans_eprOp, trace_ptrans_mul_ptrans]

omit [Fintype ι] in
theorem conjTranspose_eprOp : (eprOp ι)ᴴ = eprOp ι := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjTranspose_apply, eprOp_apply]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]

theorem eprOp_mul_eprOp : eprOp ι * eprOp ι = (Fintype.card ι : ℂ) • eprOp ι := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, eprOp_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : a = b <;> by_cases h2 : c = d
  · simp only [h1, h2, true_and, and_true, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq']
  all_goals simp [h1, h2]

theorem posSemidef_eprOp : (eprOp ι).PosSemidef := by
  have h : eprOp ι = Matrix.vecMulVec (fun x : ι × ι => if x.1 = x.2 then (1 : ℂ) else 0)
      (star fun x : ι × ι => if x.1 = x.2 then (1 : ℂ) else 0) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [eprOp_apply, vecMulVec_apply, Pi.star_apply]

    by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

end Epr

/-! ## The partial transpose of a `U ⊗ Ū` conjugation -/

omit [DecidableEq ι] in
theorem ptrans_kron_conj (U : Matrix ι ι ℂ) (τ : Matrix (ι × ι) (ι × ι) ℂ) :
    ptrans ((U ⊗ₖ U.map star) * τ * (U ⊗ₖ U.map star)ᴴ) = (U ⊗ₖ U) * ptrans τ * (U ⊗ₖ U)ᴴ := by
  have h1 : ((U.map star)ᴴ)ᵀ = U := by ext i j; simp [conjTranspose_apply]
  have h2 : (U.map star)ᵀ = Uᴴ := by ext i j; simp [conjTranspose_apply]
  rw [conjTranspose_kronecker, ptrans_kron_mul_mul_kron, conjTranspose_kronecker, h1, h2]

/-! ## The integral -/

section Integral

theorem continuous_kron_conj_conj (τ : Matrix (ι × ι) (ι × ι) ℂ) :
    Continuous fun U : UGι ι => ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) * τ *
      ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star)ᴴ := by
  have hk : Continuous fun U : UGι ι => (U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star := by
    refine continuous_matrix fun p q => ?_
    simp only [kroneckerMap_apply, map_apply]
    exact (continuous_subtype_val.matrix_elem _ _).mul
      ((continuous_subtype_val.matrix_elem _ _).star)
  exact (hk.matrix_mul continuous_const).matrix_mul hk.matrix_conjTranspose

/-- **The Haar twirl of `U ⊗ Ū` against an observable.** For `card ι = D ≥ 2` and operators `M`, `τ` on
`ℂ^ι ⊗ ℂ^ι`: `∫ tr(M (U ⊗ Ū) τ (U ⊗ Ū)†) dU = ((tr τ − e/D) tr M + (e − tr τ/D) tr(M eprOp)) / (D² − 1)`,
`e = tr(eprOp τ)`. -/
theorem integral_trace_mixed11 (hd : 2 ≤ Fintype.card ι) (M τ : Matrix (ι × ι) (ι × ι) ℂ) :
    ∫ U : UGι ι, (M * (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) * τ *
        ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star)ᴴ)).trace ∂haarι ι =
      ((τ.trace - (eprOp ι * τ).trace / (Fintype.card ι : ℂ)) * M.trace +
        ((eprOp ι * τ).trace - τ.trace / (Fintype.card ι : ℂ)) * (M * eprOp ι).trace) /
        ((Fintype.card ι : ℂ) ^ 2 - 1) := by
  have hpt : ∀ U : UGι ι, (M * (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) * τ *
      ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star)ᴴ)).trace =
      (ptrans M * (twirl2op_kk U * ptrans τ * (twirl2op_kk U)ᴴ)).trace := fun U => by
    rw [← trace_ptrans_mul_ptrans, ptrans_kron_conj]
  simp_rw [hpt]
  have hc := twirl2op_continuous_kk_conj (ι := ι) (ptrans τ)
  rw [← trace_integral_entrywise (continuous_const.matrix_mul hc), ← mul_integral_entrywise _ hc]
  have htw := twirl2_operatorι hd (ptrans τ)
  change (ptrans M * Matrix.of fun p q => ∫ U : UGι ι,
    (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ)) * ptrans τ *
      ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ))ᴴ) p q ∂haarι ι).trace = _
  rw [htw, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul,
    trace_ptrans, trace_ptrans, trace_swapOp_mul_ptrans, trace_ptrans_mul_swapOp, smul_eq_mul, smul_eq_mul]
  ring

/-- **The Haar twirl of `U ⊗ Ū` with a reference.** For an observable `M ⊗ 1_β` and an operator `σ` on
`(ℂ^ι ⊗ ℂ^ι) ⊗ ℂ^β`: `∫ tr((M ⊗ 1)((U ⊗ Ū) ⊗ 1) σ (…)†) dU = ((tr σ − e/D) tr M + (e − tr σ/D) tr(M eprOp))/(D² − 1)`
with `e = tr((eprOp ⊗ 1) σ)`. -/
theorem integral_trace_mixed11_kron {β : Type*} [Fintype β] [DecidableEq β] (hd : 2 ≤ Fintype.card ι)
    (M : Matrix (ι × ι) (ι × ι) ℂ) (σ : Matrix ((ι × ι) × β) ((ι × ι) × β) ℂ) :
    ∫ U : UGι ι, ((M ⊗ₖ (1 : Matrix β β ℂ)) *
        ((((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
        (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace ∂haarι ι =
      ((σ.trace - ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace / (Fintype.card ι : ℂ)) * M.trace +
        (((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace - σ.trace / (Fintype.card ι : ℂ)) * (M * eprOp ι).trace) /
        ((Fintype.card ι : ℂ) ^ 2 - 1) := by
  have hred : ∀ V : Matrix (ι × ι) (ι × ι) ℂ, ((M ⊗ₖ (1 : Matrix β β ℂ)) *
      ((V ⊗ₖ (1 : Matrix β β ℂ)) * σ * (V ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace =
      (M * (V * ptraceRight σ * Vᴴ)).trace := fun V => by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, trace_kronecker_one_mul,
      ptraceRight_mul_kronecker_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (M * V)]
    simp only [Matrix.mul_assoc]
  simp_rw [hred]
  rw [integral_trace_mixed11 hd M (ptraceRight σ), trace_ptraceRight, trace_kronecker_one_mul]

end Integral

/-! ## The EPR operator of one part of a bipartition -/

section Split

variable {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- The relabelling `ι × ι ≃ (A × A) × (C × C)` induced by a bipartition `e : ι ≃ A × C`. -/
def splitPair (e : ι ≃ A × C) : ι × ι ≃ (A × A) × (C × C) :=
  (e.prodCongr e).trans (Equiv.prodProdProdComm A C A C)

/-- The unnormalized EPR projector of the part `A` of a bipartition `e : ι ≃ A × C`, with the identity on the two
copies of `C`: `splitEprOp e = (eprOp A ⊗ 1_{C×C})` relabelled to `ι × ι`. Divided by `card A` it is the projector
`Ω_A ⊗ 1` onto the maximally entangled state of the two copies of `A`. -/
def splitEprOp (e : ι ≃ A × C) : Matrix (ι × ι) (ι × ι) ℂ :=
  (eprOp A ⊗ₖ (1 : Matrix (C × C) (C × C) ℂ)).submatrix (splitPair e) (splitPair e)

omit [Fintype ι] [Fintype A] [Fintype C] in
theorem eprOp_eq_submatrix (e : ι ≃ A × C) :
    eprOp ι = (eprOp A ⊗ₖ eprOp C).submatrix (splitPair e) (splitPair e) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [splitPair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodProdProdComm_apply,
    submatrix_apply, kroneckerMap_apply, eprOp_apply]
  have hx : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 := by
    rw [← Prod.ext_iff, e.apply_eq_iff_eq]
  have hx' : x' = y' ↔ (e x').1 = (e y').1 ∧ (e x').2 = (e y').2 := by
    rw [← Prod.ext_iff, e.apply_eq_iff_eq]
  by_cases h1 : (e x).1 = (e y).1 <;> by_cases h2 : (e x).2 = (e y).2 <;>
    by_cases h3 : (e x').1 = (e y').1 <;> by_cases h4 : (e x').2 = (e y').2 <;>
    simp_all

omit [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype C] in
theorem conjTranspose_splitEprOp (e : ι ≃ A × C) : (splitEprOp e)ᴴ = splitEprOp e := by
  rw [splitEprOp, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_eprOp, conjTranspose_one]

omit [DecidableEq ι] in
theorem splitEprOp_mul_self (e : ι ≃ A × C) :
    splitEprOp e * splitEprOp e = (Fintype.card A : ℂ) • splitEprOp e := by
  rw [splitEprOp, submatrix_mul_equiv, ← mul_kronecker_mul, eprOp_mul_eprOp, Matrix.one_mul, smul_kronecker]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_splitEprOp (e : ι ≃ A × C) : (splitEprOp e).PosSemidef :=
  (posSemidef_eprOp.kronecker PosSemidef.one).submatrix _

omit [DecidableEq ι] in
theorem trace_splitEprOp (e : ι ≃ A × C) :
    (splitEprOp e).trace = (Fintype.card A : ℂ) * (Fintype.card C : ℂ) ^ 2 := by
  have htr : (eprOp A).trace = (Fintype.card A : ℂ) := by
    simp [Matrix.trace, eprOp_apply, Fintype.sum_prod_type, Finset.sum_ite_eq]
  rw [splitEprOp, trace_submatrix_equiv, trace_kronecker, htr, trace_one, Fintype.card_prod]
  push_cast; ring

theorem trace_splitEprOp_mul_eprOp (e : ι ≃ A × C) :
    (splitEprOp e * eprOp ι).trace = (Fintype.card A : ℂ) ^ 2 * (Fintype.card C : ℂ) := by
  have htrA : (eprOp A).trace = (Fintype.card A : ℂ) := by
    simp [Matrix.trace, eprOp_apply, Fintype.sum_prod_type, Finset.sum_ite_eq]
  have htrC : (eprOp C).trace = (Fintype.card C : ℂ) := by
    simp [Matrix.trace, eprOp_apply, Fintype.sum_prod_type, Finset.sum_ite_eq]
  rw [splitEprOp, eprOp_eq_submatrix e, submatrix_mul_equiv, trace_submatrix_equiv, ← mul_kronecker_mul,
    trace_kronecker, eprOp_mul_eprOp, Matrix.one_mul, trace_smul, htrA, htrC, smul_eq_mul]
  ring

/-- **The Haar weight of `Ω_A ⊗ 1` after `U ⊗ Ū`, with a reference** (real form). For a bipartition
`e : ι ≃ A × C`, `D = card ι = card A · card C ≥ 2`, `c = card C`, and `σ` on `(ℂ^ι ⊗ ℂ^ι) ⊗ ℂ^β`:
`∫ re tr((Ω_A ⊗ 1)((U ⊗ Ū) ⊗ 1) σ (…)†) dU = (c² − 1)/(D² − 1) · re tr σ + (D − c²/D)/(D² − 1) · re tr((eprOp ⊗ 1) σ)`,
where `Ω_A ⊗ 1 = (card A)⁻¹ splitEprOp e`. -/
theorem integral_re_trace_splitEprOp {β : Type*} [Fintype β] [DecidableEq β] (hd : 2 ≤ Fintype.card ι)
    (e : ι ≃ A × C) (σ : Matrix ((ι × ι) × β) ((ι × ι) × β) ℂ) :
    ∫ U : UGι ι, ((((Fintype.card A : ℂ)⁻¹ • splitEprOp e) ⊗ₖ (1 : Matrix β β ℂ)) *
        ((((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
        (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace.re ∂haarι ι =
      ((Fintype.card C : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 - 1) * σ.trace.re +
        ((Fintype.card ι : ℝ) - (Fintype.card C : ℝ) ^ 2 / (Fintype.card ι : ℝ)) /
          ((Fintype.card ι : ℝ) ^ 2 - 1) * ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re := by
  have hcont : Continuous fun U : UGι ι => ((((Fintype.card A : ℂ)⁻¹ • splitEprOp e) ⊗ₖ (1 : Matrix β β ℂ)) *
      ((((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
      (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace := by
    have hk : Continuous fun U : UGι ι =>
        ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ) := by
      refine continuous_matrix fun p q => ?_
      simp only [kroneckerMap_apply, map_apply]
      exact ((continuous_subtype_val.matrix_elem _ _).mul
        ((continuous_subtype_val.matrix_elem _ _).star)).mul continuous_const
    exact (continuous_const.matrix_mul ((hk.matrix_mul continuous_const).matrix_mul
      hk.matrix_conjTranspose)).matrix_trace
  have hre := integral_re (𝕜 := ℂ) (μ := haarι ι) (integrable_of_cont hcont)
  simp only [RCLike.re_to_complex] at hre
  rw [hre, integral_trace_mixed11_kron hd]
  have hcard : (Fintype.card ι : ℂ) = (Fintype.card A : ℂ) * (Fintype.card C : ℂ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; ring
  have hA0 : (Fintype.card A : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcard
    have : (2 : ℂ) ≤ (Fintype.card ι : ℂ) := by exact_mod_cast hd
    rw [hcard] at this
    norm_num at this
  have hD : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have hD1 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have hM : (((Fintype.card A : ℂ)⁻¹ • splitEprOp e)).trace = (Fintype.card C : ℂ) ^ 2 := by
    rw [trace_smul, trace_splitEprOp, smul_eq_mul]; field_simp
  have hMe : (((Fintype.card A : ℂ)⁻¹ • splitEprOp e) * eprOp ι).trace = (Fintype.card ι : ℂ) := by
    rw [Matrix.smul_mul, trace_smul, trace_splitEprOp_mul_eprOp, smul_eq_mul, hcard]; field_simp
  rw [hM, hMe]
  set T := σ.trace
  set E := ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace
  have key : ((T - E / (Fintype.card ι : ℂ)) * (Fintype.card C : ℂ) ^ 2 +
      (E - T / (Fintype.card ι : ℂ)) * (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1) =
      ((((Fintype.card C : ℝ) ^ 2 - 1) / ((Fintype.card ι : ℝ) ^ 2 - 1) : ℝ) : ℂ) * T +
      ((((Fintype.card ι : ℝ) - (Fintype.card C : ℝ) ^ 2 / (Fintype.card ι : ℝ)) /
        ((Fintype.card ι : ℝ) ^ 2 - 1) : ℝ) : ℂ) * E := by
    push_cast
    field_simp
    ring
  rw [key, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- **Lemma 5.2's Haar bound.** Under the hypotheses of `integral_re_trace_splitEprOp`, for `σ ⪰ 0`:
`∫ re tr((Ω_A ⊗ 1)((U ⊗ Ū) ⊗ 1) σ (…)†) dU ≤ re tr σ / (card A)² + re tr((Ω ⊗ 1) σ)`, where
`Ω = eprOp / card ι` is the normalized EPR projector of `ι`. -/
theorem integral_re_trace_splitEprOp_le {β : Type*} [Fintype β] [DecidableEq β] (hd : 2 ≤ Fintype.card ι)
    (e : ι ≃ A × C) {σ : Matrix ((ι × ι) × β) ((ι × ι) × β) ℂ} (hσ : σ.PosSemidef) :
    ∫ U : UGι ι, ((((Fintype.card A : ℂ)⁻¹ • splitEprOp e) ⊗ₖ (1 : Matrix β β ℂ)) *
        ((((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ)) * σ *
        (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map star) ⊗ₖ (1 : Matrix β β ℂ))ᴴ)).trace.re ∂haarι ι ≤
      σ.trace.re / (Fintype.card A : ℝ) ^ 2 +
        ((((Fintype.card ι : ℂ)⁻¹ • eprOp ι) ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re := by
  rw [integral_re_trace_splitEprOp hd e σ]
  have hcard : (Fintype.card ι : ℝ) = (Fintype.card A : ℝ) * (Fintype.card C : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; ring
  have hD2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hA1 : (1 : ℝ) ≤ Fintype.card A := by
    have : 0 < Fintype.card A := by
      have := Fintype.card_congr e; rw [Fintype.card_prod] at this
      rcases Nat.eq_zero_or_pos (Fintype.card A) with h | h
      · rw [h, zero_mul] at this; omega
      · exact h
    exact_mod_cast this
  have hC1 : (1 : ℝ) ≤ Fintype.card C := by
    have : 0 < Fintype.card C := by
      have := Fintype.card_congr e; rw [Fintype.card_prod] at this
      rcases Nat.eq_zero_or_pos (Fintype.card C) with h | h
      · rw [h, mul_zero] at this; omega
      · exact h
    exact_mod_cast this
  have hT : 0 ≤ σ.trace.re := by simpa using re_trace_mul_nonneg PosSemidef.one hσ
  have hE : 0 ≤ ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re :=
    re_trace_mul_nonneg (posSemidef_eprOp.kronecker PosSemidef.one) hσ
  have hEn : ((((Fintype.card ι : ℂ)⁻¹ • eprOp ι) ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re =
      ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re / (Fintype.card ι : ℝ) := by
    rw [smul_kronecker, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    ring
  rw [hEn]
  set D := (Fintype.card ι : ℝ)
  set a := (Fintype.card A : ℝ)
  set c := (Fintype.card C : ℝ)
  have hD1 : 0 < D ^ 2 - 1 := by nlinarith
  have h1 : (c ^ 2 - 1) / (D ^ 2 - 1) ≤ 1 / a ^ 2 := by
    rw [div_le_div_iff₀ hD1 (by positivity), hcard]
    nlinarith
  have h2 : (D - c ^ 2 / D) / (D ^ 2 - 1) ≤ 1 / D := by
    rw [div_le_div_iff₀ hD1 (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith
  calc (c ^ 2 - 1) / (D ^ 2 - 1) * σ.trace.re + (D - c ^ 2 / D) / (D ^ 2 - 1) *
        ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re
      ≤ 1 / a ^ 2 * σ.trace.re + 1 / D * ((eprOp ι ⊗ₖ (1 : Matrix β β ℂ)) * σ).trace.re :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hT) (mul_le_mul_of_nonneg_right h2 hE)
    _ = _ := by ring

end Split

end Rqc

end
