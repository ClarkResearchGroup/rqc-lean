import ExactEntropy.NoisyA.Twirl2
import BlockEquilibration.Quantum.Statement

/-!
# The degree-two twirl on an arbitrary index type

`NoisyA.twirl2g_eq` for an operator `Z` on `ι × ι`, not just `A ⊗ B`, with `ι ≃ Fin d`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace BlockEquilibration

open ExactEntropyStatement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The swap on `ι × ι`. -/
def swapIdx (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p p' => if p.1 = p'.2 ∧ p.2 = p'.1 then 1 else 0

private theorem continuous_conj_two {κ : Type*} [Fintype κ] [DecidableEq κ] (f : U d → Matrix κ κ ℂ)
    (hf : Continuous f) (Z : Matrix (κ × κ) (κ × κ) ℂ) :
    Continuous fun u => (f u ⊗ₖ f u) * Z * (f u ⊗ₖ f u)ᴴ := by
  have h : Continuous fun u => f u ⊗ₖ f u := continuous_matrix fun p q => by
    show Continuous fun u => f u p.1 q.1 * f u p.2 q.2
    exact (hf.matrix_elem _ _).mul (hf.matrix_elem _ _)
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

private theorem trace_submatrix_equiv' {α β : Type*} [Fintype α] [Fintype β] (E : α ≃ β)
    (A : Matrix β β ℂ) : (A.submatrix E E).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact E.sum_comp fun i => A i i

/-- The right-hand side of the twirl formula on `Fin d`. -/
private def rhs (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℂ) * Z.trace - (HaarTwirl.swapOp * Z).trace) / (d * ((d : ℂ) ^ 2 - 1))) •
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
    (((d : ℂ) * (HaarTwirl.swapOp * Z).trace - Z.trace) / (d * ((d : ℂ) ^ 2 - 1))) • HaarTwirl.swapOp

private theorem rhs_add (Z Z' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    rhs (Z + Z') = rhs Z + rhs Z' := by
  ext a b
  simp only [rhs, Matrix.mul_add, Matrix.trace_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem rhs_kronecker (hd : 2 ≤ d) (A B : Matrix (Fin d) (Fin d) ℂ) :
    NoisyA.twirl2g A B = rhs (A ⊗ₖ B) := by
  have hS : (HaarTwirl.swapOp * (A ⊗ₖ B)).trace = (A * B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, HaarTwirl.swapOp, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.kronecker_apply]
    simp [ite_and, Finset.sum_ite_eq, mul_comm]
    exact Finset.sum_comm
  rw [NoisyA.twirl2g_eq A B hd, rhs, hS, Matrix.trace_kronecker]

private theorem twirl_fin (hd : 2 ≤ d) (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (a b : Fin d × Fin d) :
    ∫ u : U d, (((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (u : Matrix (Fin d) (Fin d) ℂ)) * Z *
      ((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (u : Matrix (Fin d) (Fin d) ℂ))ᴴ) a b
        ∂(haar : Measure (U d)) = rhs Z a b := by
  have hint : ∀ (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a b : Fin d × Fin d),
      Integrable (fun u : U d => (((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
        (u : Matrix (Fin d) (Fin d) ℂ)) * Z * ((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
        (u : Matrix (Fin d) (Fin d) ℂ))ᴴ) a b) (haar : Measure (U d)) := fun Z a b =>
    HaarTwirl.integrable_entry _ (continuous_conj_two _ HaarTwirl.continuous_coe Z) a b
  induction Z using Matrix.induction_on' generalizing a b with
  | h_zero =>
    have h : rhs (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 0 := by
      ext a b; simp [rhs]
    simp [h]
  | h_add Z Z' hZ hZ' =>
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    rw [integral_add (hint Z a b) (hint Z' a b), hZ, hZ', rhs_add, Matrix.add_apply]
  | h_std_basis p q x =>
    have hZ : Matrix.single p q x =
        Matrix.single p.1 q.1 x ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only [Matrix.single_apply, Matrix.kronecker_apply, Prod.mk.injEq]
      by_cases h1 : p1 = i <;> by_cases h2 : p2 = j <;> by_cases h3 : q1 = k <;>
        by_cases h4 : q2 = l <;> simp [h1, h2, h3, h4]
    rw [hZ, ← rhs_kronecker hd]
    show _ = ∫ U : U d, _ ∂HaarTwirl.haarU
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Matrix.conjTranspose_kronecker]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    rfl

/-- For `2 ≤ d`: `∫ (V ⊗ V) Z (V ⊗ V)† dV = x·1 + y·SWAP`, with `V` a Haar unitary read through
`e : ι ≃ Fin d`, `x = (d tr Z - tr(SWAP Z))/(d(d²-1))` and `y = (d tr(SWAP Z) - tr Z)/(d(d²-1))`. -/
theorem twirl_general (e : ι ≃ Fin d) (hd : 2 ≤ d) (Z : Matrix (ι × ι) (ι × ι) ℂ) (a b : ι × ι) :
    ∫ u : U d, (let V := (u : Matrix (Fin d) (Fin d) ℂ).submatrix e e
      (V ⊗ₖ V) * Z * (V ⊗ₖ V)ᴴ) a b ∂(haar : Measure (U d)) =
      ((((d : ℂ) * Z.trace - (swapIdx ι * Z).trace) / (d * ((d : ℂ) ^ 2 - 1))) •
          (1 : Matrix (ι × ι) (ι × ι) ℂ) +
        (((d : ℂ) * (swapIdx ι * Z).trace - Z.trace) / (d * ((d : ℂ) ^ 2 - 1))) • swapIdx ι) a b := by
  let E : ι × ι ≃ Fin d × Fin d := Equiv.prodCongr e e
  let Z' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Z.submatrix E.symm E.symm
  have hZ : Z = Z'.submatrix E E := by ext x y; simp [Z']
  have hS : swapIdx ι = HaarTwirl.swapOp.submatrix E E := by
    ext x y
    simp [swapIdx, HaarTwirl.swapOp, E]
  have htr : Z.trace = Z'.trace := by rw [hZ]; exact trace_submatrix_equiv' E Z'
  have htrS : (swapIdx ι * Z).trace = (HaarTwirl.swapOp * Z').trace := by
    rw [hS, hZ, Matrix.submatrix_mul_equiv]
    exact trace_submatrix_equiv' E _
  have hconj : ∀ u : U d, (let V := (u : Matrix (Fin d) (Fin d) ℂ).submatrix e e
      (V ⊗ₖ V) * Z * (V ⊗ₖ V)ᴴ) a b =
      (((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (u : Matrix (Fin d) (Fin d) ℂ)) * Z' *
        ((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (u : Matrix (Fin d) (Fin d) ℂ))ᴴ) (E a) (E b) := by
    intro u
    have hV : ((u : Matrix (Fin d) (Fin d) ℂ).submatrix e e) ⊗ₖ
        ((u : Matrix (Fin d) (Fin d) ℂ).submatrix e e) =
        ((u : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (u : Matrix (Fin d) (Fin d) ℂ)).submatrix E E := by
      ext x y; simp [E]
    simp only [hV]
    rw [hZ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    rfl
  simp only [hconj]
  rw [twirl_fin hd Z' (E a) (E b), htr, htrS]
  have h1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (E a) (E b) =
      (1 : Matrix (ι × ι) (ι × ι) ℂ) a b := by
    simp [Matrix.one_apply]
  simp only [rhs, Matrix.add_apply, Matrix.smul_apply, h1, hS, Matrix.submatrix_apply]

/-- The integrand of `twirl_general` is continuous, hence integrable. -/
theorem twirl_integrable (e : ι ≃ Fin d) (Z : Matrix (ι × ι) (ι × ι) ℂ) (a b : ι × ι) :
    Integrable (fun u : U d => (let V := (u : Matrix (Fin d) (Fin d) ℂ).submatrix e e
      (V ⊗ₖ V) * Z * (V ⊗ₖ V)ᴴ) a b) (haar : Measure (U d)) :=
  HaarTwirl.integrable_entry _ (continuous_conj_two _
    (HaarTwirl.continuous_coe.matrix_submatrix e e) Z) a b

end BlockEquilibration
