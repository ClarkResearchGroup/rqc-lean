import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import RqcLean.Matrix.Adjoint

/-!
# Unitary dilation of a Kraus family on a system with an ancilla

A system `ι` with an ancilla `α` (index type `ι × α`), and a trace-preserving Kraus family
`K : κ → Matrix (ι × α) (ι × α) ℂ` (`∑ⱼ Kⱼᴴ Kⱼ = 1`). The channel `X ↦ ∑ⱼ Kⱼ X Kⱼᴴ` is realized by one unitary on the
system with the larger ancilla `α ⊕ α × κ`, and every operator `A ⊗ 1` on the system commutes with the splitting of the
ancilla. So an experiment that interleaves operators `A ⊗ 1` on the system with an arbitrary channel is an experiment
that interleaves them with a unitary, and its outcome probabilities are unchanged (`trace_dilation`).

The construction: `stackK K : Matrix (ι × (α × κ)) (ι × α)`, `(y, (b, j)), c ↦ Kⱼ (y, b) c`, is an isometry
(`conjTranspose_stackK_mul_stackK`), and for an isometry `W` the self-adjoint matrix
`fromBlocks 0 Wᴴ W (1 − W Wᴴ)` is unitary (`isoDilation_mem_unitary`). The ancilla splitting is
`Equiv.prodSumDistrib : ι × (α ⊕ α × κ) ≃ (ι × α) ⊕ (ι × (α × κ))`.

## Main results

* `posSemidef_fromBlocks_diag`: a block-diagonal matrix with positive semidefinite blocks is positive semidefinite;
* `stackK`, `diagK` (the block-diagonal copy `M ⊗ 1_κ` on `ι × (α × κ)`), `conjTranspose_stackK_mul_stackK`,
  `trace_diagK_mul_stackK`, `posSemidef_diagK`, `one_sub_diagK`;
* `isoDilation_mem_unitary`: `fromBlocks 0 Wᴴ W (1 − W Wᴴ)` is unitary when `Wᴴ W = 1`;
* `dilU`, `dilState`, `dilEffect`: the unitary, the input state and the effect on `ι × (α ⊕ α × κ)`;
  `dilU_mem_unitary`, `posSemidef_dilState`, `trace_dilState`, `posSemidef_dilEffect`,
  `posSemidef_one_sub_dilEffect`;
* `trace_dilation`: `tr(E' Y ρ' Yᴴ) = ∑ⱼ tr(M Yⱼ ρ Yⱼᴴ)` for `Y = (A₂ ⊗ 1) dilU K (A₁ ⊗ 1)` and
  `Yⱼ = (A₂ ⊗ 1) Kⱼ (A₁ ⊗ 1)`, for all matrices `A₁, A₂` on the system.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Rqc

/-! ## Block-diagonal matrices -/

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A block-diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
theorem posSemidef_fromBlocks_diag {A : Matrix m m ℂ} {D : Matrix n n ℂ} (hA : A.PosSemidef)
    (hD : D.PosSemidef) : (fromBlocks A 0 0 D).PosSemidef := by
  have h : fromBlocks A 0 0 D =
      fromRows (1 : Matrix m m ℂ) (0 : Matrix n m ℂ) * A * (fromRows (1 : Matrix m m ℂ) (0 : Matrix n m ℂ))ᴴ +
        fromRows (0 : Matrix m n ℂ) (1 : Matrix n n ℂ) * D *
          (fromRows (0 : Matrix m n ℂ) (1 : Matrix n n ℂ))ᴴ := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul, fromRows_mul, mul_fromCols, mul_fromCols]
    ext (i | i) (j | j) <;> simp
  rw [h]
  exact (hA.mul_mul_conjTranspose_same _).add (hD.mul_mul_conjTranspose_same _)

omit [DecidableEq m] [DecidableEq n] in
theorem trace_fromBlocks' (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

omit [DecidableEq m] in
theorem trace_submatrix_equiv {l : Type*} [Fintype l] (M : Matrix m m ℂ) (e : l ≃ m) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp fun i => M i i

end Blocks

/-! ## Isometric dilation -/

section Iso

variable {H K : Type*} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

/-- The self-adjoint dilation `fromBlocks 0 Wᴴ W (1 − W Wᴴ)` of `W : H → K`. -/
def isoDilation (W : Matrix K H ℂ) : Matrix (H ⊕ K) (H ⊕ K) ℂ := fromBlocks 0 Wᴴ W (1 - W * Wᴴ)

theorem isoDilation_mem_unitary {W : Matrix K H ℂ} (hW : Wᴴ * W = 1) :
    isoDilation W ∈ unitary (Matrix (H ⊕ K) (H ⊕ K) ℂ) := by
  have hsa : (isoDilation W)ᴴ = isoDilation W := by
    simp [isoDilation, fromBlocks_conjTranspose, Matrix.conjTranspose_sub]
  have h1 : Wᴴ * (1 - W * Wᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul, sub_self]
  have h2 : (1 - W * Wᴴ) * W = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self]
  have h3 : W * Wᴴ + (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 := by
    have hP : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
    have : (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
    rw [this, add_sub_cancel]
  have hsq : isoDilation W * isoDilation W = 1 := by
    rw [isoDilation, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hW, h1, h2, h3]
    exact fromBlocks_one
  rw [mem_unitary_iff_conjTranspose, hsa]
  exact ⟨hsq, hsq⟩

end Iso

/-! ## Stacks of a family of matrices -/

section Stack

variable {ι α κ : Type*} [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] [DecidableEq α] [DecidableEq κ]

/-- The stack `(y, (b, j)), c ↦ Fⱼ (y, b) c` of a family `F : κ → Matrix (ι × α) γ ℂ`. -/
def stackK {γ : Type*} (F : κ → Matrix (ι × α) γ ℂ) : Matrix (ι × (α × κ)) γ ℂ :=
  Matrix.of fun r c => F r.2.2 (r.1, r.2.1) c

/-- The block-diagonal copy `(y, (b, j)), (x, (a, j')) ↦ [j = j'] M (y, b) (x, a)` of `M`. -/
def diagK (κ : Type*) [DecidableEq κ] (M : Matrix (ι × α) (ι × α) ℂ) :
    Matrix (ι × (α × κ)) (ι × (α × κ)) ℂ :=
  Matrix.of fun r s => if r.2.2 = s.2.2 then M (r.1, r.2.1) (s.1, s.2.1) else 0

omit [DecidableEq ι] [DecidableEq α] [DecidableEq κ] in
theorem sum_stack {β : Type*} [AddCommMonoid β] (f : ι × (α × κ) → β) :
    ∑ r, f r = ∑ j, ∑ yb : ι × α, f (yb.1, (yb.2, j)) := by
  calc ∑ r, f r = ∑ p : κ × (ι × α), f (p.2.1, (p.2.2, p.1)) :=
        Fintype.sum_equiv
          ⟨fun r => (r.2.2, (r.1, r.2.1)), fun p => (p.2.1, (p.2.2, p.1)), fun _ => rfl, fun _ => rfl⟩
          _ _ fun _ => rfl
    _ = ∑ j, ∑ yb : ι × α, f (yb.1, (yb.2, j)) := Fintype.sum_prod_type _

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] [DecidableEq α] [DecidableEq κ] in
theorem stackK_mul {γ δ : Type*} [Fintype γ] (F : κ → Matrix (ι × α) γ ℂ) (N : Matrix γ δ ℂ) :
    stackK F * N = stackK fun j => F j * N := by
  ext r c
  simp [stackK, Matrix.mul_apply]

omit [DecidableEq ι] [DecidableEq α] [DecidableEq κ] in
theorem conjTranspose_stackK_mul_stackK {γ δ : Type*} (F : κ → Matrix (ι × α) γ ℂ)
    (G : κ → Matrix (ι × α) δ ℂ) : (stackK F)ᴴ * stackK G = ∑ j, (F j)ᴴ * G j := by
  ext c d
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
  rw [sum_stack]
  rfl

omit [DecidableEq ι] in
theorem kron_one_mul_stackK {γ : Type*} (A : Matrix ι ι ℂ) (F : κ → Matrix (ι × α) γ ℂ) :
    (A ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ)) * stackK F =
      stackK fun j => (A ⊗ₖ (1 : Matrix α α ℂ)) * F j := by
  ext ⟨y, b, j⟩ c
  simp only [Matrix.mul_apply, stackK, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [sum_stack]
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp [Matrix.one_apply]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun yb _ => ?_
    simp [Ne.symm hj']
  · simp

omit [DecidableEq ι] [DecidableEq α] in
theorem trace_diagK_mul_stackK {γ : Type*} [Fintype γ] (M : Matrix (ι × α) (ι × α) ℂ)
    (F G : κ → Matrix (ι × α) γ ℂ) :
    (diagK κ M * (stackK F * (stackK G)ᴴ)).trace = ∑ j, (M * (F j * (G j)ᴴ)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagK, stackK, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  rw [sum_stack]
  dsimp only
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun yb _ => ?_
  rw [sum_stack]
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun xa _ => ?_
    simp [Ne.symm hj']
  · simp

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] [DecidableEq α] in
/-- `diagK κ M` is `M ⊗ 1_κ` with the indices regrouped. -/
theorem diagK_eq_submatrix (M : Matrix (ι × α) (ι × α) ℂ) :
    diagK κ M = (M ⊗ₖ (1 : Matrix κ κ ℂ)).submatrix (fun r => ((r.1, r.2.1), r.2.2)) fun r => ((r.1, r.2.1), r.2.2) := by
  ext ⟨y, b, j⟩ ⟨x, a, j'⟩
  by_cases h : j = j' <;> simp [diagK, h]

omit [DecidableEq ι] [DecidableEq α] in
theorem posSemidef_diagK {M : Matrix (ι × α) (ι × α) ℂ} (hM : M.PosSemidef) : (diagK κ M).PosSemidef := by
  rw [diagK_eq_submatrix]
  exact (hM.kronecker PosSemidef.one).submatrix _

omit [Fintype ι] [Fintype α] [Fintype κ] in
theorem one_sub_diagK (M : Matrix (ι × α) (ι × α) ℂ) : 1 - diagK κ M = diagK κ (1 - M) := by
  ext ⟨y, b, j⟩ ⟨x, a, j'⟩
  simp only [diagK, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : j = j' <;> simp [h]

end Stack

/-! ## The dilation -/

section Dilation

variable {ι α κ : Type*} [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] [DecidableEq α] [DecidableEq κ]

/-- The splitting `ι × (α ⊕ α × κ) ≃ (ι × α) ⊕ (ι × (α × κ))` of the enlarged register. -/
abbrev dilEquiv (ι α κ : Type*) : ι × (α ⊕ α × κ) ≃ (ι × α) ⊕ (ι × (α × κ)) := Equiv.prodSumDistrib ι α (α × κ)

/-- The unitary dilation of the Kraus family `K`. -/
def dilU (K : κ → Matrix (ι × α) (ι × α) ℂ) : Matrix (ι × (α ⊕ α × κ)) (ι × (α ⊕ α × κ)) ℂ :=
  (isoDilation (stackK K)).submatrix (dilEquiv ι α κ) (dilEquiv ι α κ)

/-- The input state `ρ` placed in the first summand of the ancilla. -/
def dilState (κ : Type*) (ρ : Matrix (ι × α) (ι × α) ℂ) : Matrix (ι × (α ⊕ α × κ)) (ι × (α ⊕ α × κ)) ℂ :=
  (fromBlocks ρ 0 0 0).submatrix (dilEquiv ι α κ) (dilEquiv ι α κ)

/-- The effect `M ⊗ 1_κ` on the second summand of the ancilla, `0` on the first. -/
def dilEffect (κ : Type*) [DecidableEq κ] (M : Matrix (ι × α) (ι × α) ℂ) :
    Matrix (ι × (α ⊕ α × κ)) (ι × (α ⊕ α × κ)) ℂ :=
  (fromBlocks 0 0 0 (diagK κ M)).submatrix (dilEquiv ι α κ) (dilEquiv ι α κ)

theorem dilU_mem_unitary {K : κ → Matrix (ι × α) (ι × α) ℂ} (hK : ∑ j, (K j)ᴴ * K j = 1) :
    dilU K ∈ unitary (Matrix (ι × (α ⊕ α × κ)) (ι × (α ⊕ α × κ)) ℂ) := by
  have hu := isoDilation_mem_unitary (W := stackK K) (by rw [conjTranspose_stackK_mul_stackK, hK])
  rw [mem_unitary_iff_conjTranspose] at hu ⊢
  unfold dilU
  rw [Matrix.conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hu.1, hu.2]
  exact ⟨submatrix_one_equiv _, submatrix_one_equiv _⟩

theorem posSemidef_dilState {ρ : Matrix (ι × α) (ι × α) ℂ} (hρ : ρ.PosSemidef) :
    (dilState κ ρ).PosSemidef :=
  (posSemidef_fromBlocks_diag hρ PosSemidef.zero).submatrix _

omit [DecidableEq ι] [DecidableEq α] [DecidableEq κ] in
theorem trace_dilState (ρ : Matrix (ι × α) (ι × α) ℂ) : (dilState κ ρ).trace = ρ.trace := by
  rw [dilState, trace_submatrix_equiv, trace_fromBlocks', Matrix.trace_zero, add_zero]

theorem posSemidef_dilEffect {M : Matrix (ι × α) (ι × α) ℂ} (hM : M.PosSemidef) :
    (dilEffect κ M).PosSemidef :=
  (posSemidef_fromBlocks_diag PosSemidef.zero (posSemidef_diagK hM)).submatrix _

theorem posSemidef_one_sub_dilEffect {M : Matrix (ι × α) (ι × α) ℂ} (hM : (1 - M).PosSemidef) :
    (1 - dilEffect κ M).PosSemidef := by
  have h : 1 - dilEffect κ M = (fromBlocks 1 0 0 (diagK κ (1 - M))).submatrix (dilEquiv ι α κ) (dilEquiv ι α κ) := by
    rw [← one_sub_diagK]
    ext ⟨y, b⟩ ⟨x, a⟩
    rcases b with b | b <;> rcases a with a | a <;> simp [dilEffect, Matrix.one_apply]
  rw [h]
  exact (posSemidef_fromBlocks_diag PosSemidef.one (posSemidef_diagK hM)).submatrix _

omit [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] in
/-- `A ⊗ 1` on the enlarged register is block diagonal. -/
theorem kron_one_eq_fromBlocks (A : Matrix ι ι ℂ) :
    A ⊗ₖ (1 : Matrix (α ⊕ α × κ) (α ⊕ α × κ) ℂ) =
      (fromBlocks (A ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (A ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ))).submatrix
        (dilEquiv ι α κ) (dilEquiv ι α κ) := by
  ext ⟨y, b⟩ ⟨x, a⟩
  rcases b with b | b <;> rcases a with a | a <;> simp [Matrix.one_apply]

/-- Outcome probabilities are unchanged by the dilation: for all matrices `A₁, A₂` on the system,
`tr(E' Y ρ' Yᴴ) = ∑ⱼ tr(M Yⱼ ρ Yⱼᴴ)` with `Y = (A₂ ⊗ 1) dilU K (A₁ ⊗ 1)` and `Yⱼ = (A₂ ⊗ 1) Kⱼ (A₁ ⊗ 1)`. -/
theorem trace_dilation (A₁ A₂ : Matrix ι ι ℂ) (K : κ → Matrix (ι × α) (ι × α) ℂ)
    (ρ M : Matrix (ι × α) (ι × α) ℂ) :
    (dilEffect κ M * ((A₂ ⊗ₖ (1 : Matrix (α ⊕ α × κ) (α ⊕ α × κ) ℂ)) * dilU K *
        (A₁ ⊗ₖ (1 : Matrix (α ⊕ α × κ) (α ⊕ α × κ) ℂ)) * dilState κ ρ *
        ((A₂ ⊗ₖ (1 : Matrix (α ⊕ α × κ) (α ⊕ α × κ) ℂ)) * dilU K *
          (A₁ ⊗ₖ (1 : Matrix (α ⊕ α × κ) (α ⊕ α × κ) ℂ)))ᴴ)).trace =
      ∑ j, (M * ((A₂ ⊗ₖ (1 : Matrix α α ℂ)) * K j * (A₁ ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        ((A₂ ⊗ₖ (1 : Matrix α α ℂ)) * K j * (A₁ ⊗ₖ (1 : Matrix α α ℂ)))ᴴ)).trace := by
  set Z : Matrix (ι × (α × κ)) (ι × α) ℂ :=
    (A₂ ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ)) * stackK K * (A₁ ⊗ₖ (1 : Matrix α α ℂ)) with hZ
  have hZs : Z = stackK fun j => (A₂ ⊗ₖ (1 : Matrix α α ℂ)) * K j * (A₁ ⊗ₖ (1 : Matrix α α ℂ)) := by
    rw [hZ, kron_one_mul_stackK, stackK_mul]
  have hblk : (fromBlocks 0 0 0 (diagK κ M)) *
      ((fromBlocks (A₂ ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (A₂ ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ))) *
        isoDilation (stackK K) *
        (fromBlocks (A₁ ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (A₁ ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ))) *
        fromBlocks ρ 0 0 0 *
        ((fromBlocks (A₂ ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (A₂ ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ))) *
          isoDilation (stackK K) *
          (fromBlocks (A₁ ⊗ₖ (1 : Matrix α α ℂ)) 0 0 (A₁ ⊗ₖ (1 : Matrix (α × κ) (α × κ) ℂ))))ᴴ) =
      fromBlocks 0 0 0 (diagK κ M * (Z * ρ * Zᴴ)) := by
    simp only [isoDilation, fromBlocks_multiply, fromBlocks_conjTranspose, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.conjTranspose_zero, hZ, Matrix.mul_assoc]
  rw [kron_one_eq_fromBlocks, kron_one_eq_fromBlocks, dilU, dilState, dilEffect]
  simp only [submatrix_mul_equiv, Matrix.conjTranspose_submatrix]
  rw [trace_submatrix_equiv, hblk, trace_fromBlocks', Matrix.trace_zero, zero_add, hZs, stackK_mul,
    trace_diagK_mul_stackK]

end Dilation

end Rqc
