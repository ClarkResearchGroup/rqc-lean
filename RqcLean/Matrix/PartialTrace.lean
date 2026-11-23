import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# Partial traces on a bipartite index `ι × κ`

For a complex matrix `M` indexed by `ι × κ` (an operator on `ℂ^ι ⊗ ℂ^κ`, the Kronecker convention of
`Matrix.kroneckerMap`):

* `ptraceRight M : Matrix ι ι ℂ` traces out the right factor, `(ptraceRight M) i j = ∑ k, M (i, k) (j, k)`;
* `ptraceLeft M : Matrix κ κ ℂ` traces out the left factor, `(ptraceLeft M) k l = ∑ i, M (i, k) (i, l)`.

Main results (each has its mirror image for `ptraceLeft`):
* linearity: `ptraceRight_add`, `ptraceRight_sub`, `ptraceRight_neg`, `ptraceRight_smul`, `ptraceRight_zero`,
  `ptraceRight_sum`;
* the trace is preserved: `trace_ptraceRight`;
* `ptraceRight_kronecker : ptraceRight (A ⊗ₖ B) = trace B • A`;
* local operators pass through: `ptraceRight_kronecker_one_mul_mul :
  ptraceRight ((A ⊗ₖ 1) * M * (A' ⊗ₖ 1)) = A * ptraceRight M * A'` (one-sided versions
  `ptraceRight_kronecker_one_mul`, `ptraceRight_mul_kronecker_one`);
* `trace_kronecker_one_mul : trace ((A ⊗ₖ 1) * M) = trace (A * ptraceRight M)`;
* the entries of `(A ⊗ₖ 1) * N * (A' ⊗ₖ 1)` are `A * (a block of N) * A'` (`kronecker_one_mul_mul_apply`);
* the partial trace over the left factor ignores conjugation by `A ⊗ 1` with `A' A = 1`
  (`ptraceLeft_kronecker_one_conj`, from the cyclicity `ptraceLeft_kronecker_one_mul_comm`);
* adjoints: `ptraceRight_conjTranspose : ptraceRight Mᴴ = (ptraceRight M)ᴴ`.

Mathlib has no partial trace at the pinned revision.
-/

open Matrix Kronecker

noncomputable section

namespace Rqc

variable {ι κ : Type*}

/-! ## Definitions and linearity -/

section Right

variable [Fintype κ]

/-- the partial trace over the right factor: `(ptraceRight M) i j = ∑ k, M (i, k) (j, k)` -/
def ptraceRight (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ k, M (i, k) (j, k)

@[simp] theorem ptraceRight_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    ptraceRight M i j = ∑ k, M (i, k) (j, k) := rfl

variable (M N : Matrix (ι × κ) (ι × κ) ℂ)

theorem ptraceRight_add : ptraceRight (M + N) = ptraceRight M + ptraceRight N := by
  ext i j; simp [Finset.sum_add_distrib]

theorem ptraceRight_sub : ptraceRight (M - N) = ptraceRight M - ptraceRight N := by
  ext i j; simp [Finset.sum_sub_distrib]

theorem ptraceRight_neg : ptraceRight (-M) = -ptraceRight M := by
  ext i j; simp

theorem ptraceRight_smul (c : ℂ) : ptraceRight (c • M) = c • ptraceRight M := by
  ext i j; simp [Finset.mul_sum]

theorem ptraceRight_zero : ptraceRight (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  ext i j; simp

theorem ptraceRight_sum {α : Type*} (s : Finset α) (F : α → Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceRight (∑ a ∈ s, F a) = ∑ a ∈ s, ptraceRight (F a) := by
  ext i j
  simp only [ptraceRight_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem ptraceRight_conjTranspose : ptraceRight (Mᴴ) = (ptraceRight M)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem ptraceRight_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ptraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp [kroneckerMap_apply, Matrix.trace, Finset.mul_sum, mul_comm]

end Right

section Left

variable [Fintype ι]

/-- the partial trace over the left factor: `(ptraceLeft M) k l = ∑ i, M (i, k) (i, l)` -/
def ptraceLeft (M : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun k l => ∑ i, M (i, k) (i, l)

@[simp] theorem ptraceLeft_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (k l : κ) :
    ptraceLeft M k l = ∑ i, M (i, k) (i, l) := rfl

variable (M N : Matrix (ι × κ) (ι × κ) ℂ)

theorem ptraceLeft_add : ptraceLeft (M + N) = ptraceLeft M + ptraceLeft N := by
  ext i j; simp [Finset.sum_add_distrib]

theorem ptraceLeft_sub : ptraceLeft (M - N) = ptraceLeft M - ptraceLeft N := by
  ext i j; simp [Finset.sum_sub_distrib]

theorem ptraceLeft_neg : ptraceLeft (-M) = -ptraceLeft M := by
  ext i j; simp

theorem ptraceLeft_smul (c : ℂ) : ptraceLeft (c • M) = c • ptraceLeft M := by
  ext i j; simp [Finset.mul_sum]

theorem ptraceLeft_zero : ptraceLeft (0 : Matrix (ι × κ) (ι × κ) ℂ) = 0 := by
  ext i j; simp

theorem ptraceLeft_sum {α : Type*} (s : Finset α) (F : α → Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceLeft (∑ a ∈ s, F a) = ∑ a ∈ s, ptraceLeft (F a) := by
  ext i j
  simp only [ptraceLeft_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem ptraceLeft_conjTranspose : ptraceLeft (Mᴴ) = (ptraceLeft M)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem ptraceLeft_kronecker (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ptraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext k l
  simp [kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

end Left

/-! ## The trace -/

section Trace

variable [Fintype ι] [Fintype κ]

theorem trace_ptraceRight (M : Matrix (ι × κ) (ι × κ) ℂ) : (ptraceRight M).trace = M.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type]

theorem trace_ptraceLeft (M : Matrix (ι × κ) (ι × κ) ℂ) : (ptraceLeft M).trace = M.trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm (γ := κ)]

end Trace

/-! ## Local operators pass through the partial trace -/

/-! ### Entries of products with `A ⊗ₖ 1` and `1 ⊗ₖ B` -/

section Entries

variable [Fintype ι] [Fintype κ]

theorem kronecker_one_mul_apply [DecidableEq κ] (A : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ)
    (i : ι) (k : κ) (j : ι) (l : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M) (i, k) (j, l) = ∑ i', A i i' * M (i', k) (j, l) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single k]
  · simp [kroneckerMap_apply]
  · intro k' _ hk'
    simp [kroneckerMap_apply, Ne.symm hk']
  · simp

theorem mul_kronecker_one_apply [DecidableEq κ] (M : Matrix (ι × κ) (ι × κ) ℂ) (A : Matrix ι ι ℂ)
    (i : ι) (k : κ) (j : ι) (l : κ) :
    (M * (A ⊗ₖ (1 : Matrix κ κ ℂ))) (i, k) (j, l) = ∑ j', M (i, k) (j', l) * A j' j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [kroneckerMap_apply]
  · intro l' _ hl'
    simp [kroneckerMap_apply, hl']
  · simp

theorem one_kronecker_mul_apply [DecidableEq ι] (B : Matrix κ κ ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ)
    (i : ι) (k : κ) (j : ι) (l : κ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ B) * M) (i, k) (j, l) = ∑ k', B k k' * M (i, k') (j, l) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [kroneckerMap_apply]
  · intro i' _ hi'
    simp [kroneckerMap_apply, Ne.symm hi']
  · simp

theorem mul_one_kronecker_apply [DecidableEq ι] (M : Matrix (ι × κ) (ι × κ) ℂ) (B : Matrix κ κ ℂ)
    (i : ι) (k : κ) (j : ι) (l : κ) :
    (M * ((1 : Matrix ι ι ℂ) ⊗ₖ B)) (i, k) (j, l) = ∑ l', M (i, k) (j, l') * B l' l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [kroneckerMap_apply]
  · intro j' _ hj'
    simp [kroneckerMap_apply, hj']
  · simp

/-- the `(k, k')` block of `(A ⊗ 1) N (A' ⊗ 1)` is `A · (the (k, k') block of N) · A'` -/
theorem kronecker_one_mul_mul_apply [DecidableEq κ] (A A' : Matrix ι ι ℂ)
    (N : Matrix (ι × κ) (ι × κ) ℂ) (i : ι) (k : κ) (j : ι) (l : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * N * (A' ⊗ₖ (1 : Matrix κ κ ℂ))) (i, k) (j, l) =
      (A * Matrix.of (fun a b => N (a, k) (b, l)) * A') i j := by
  rw [mul_kronecker_one_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [kronecker_one_mul_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.sum_mul]

end Entries

section LocalRight

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem ptraceRight_kronecker_one_mul (A : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceRight ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M) = A * ptraceRight M := by
  ext i j
  simp only [ptraceRight_apply, kronecker_one_mul_apply]
  rw [Matrix.mul_apply]
  simp only [ptraceRight_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ptraceRight_mul_kronecker_one (M : Matrix (ι × κ) (ι × κ) ℂ) (A : Matrix ι ι ℂ) :
    ptraceRight (M * (A ⊗ₖ (1 : Matrix κ κ ℂ))) = ptraceRight M * A := by
  ext i j
  simp only [ptraceRight_apply, mul_kronecker_one_apply]
  rw [Matrix.mul_apply]
  simp only [ptraceRight_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- `ptraceRight ((A ⊗ 1) M (A' ⊗ 1)) = A (ptraceRight M) A'` -/
theorem ptraceRight_kronecker_one_mul_mul (A A' : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceRight ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M * (A' ⊗ₖ (1 : Matrix κ κ ℂ))) =
      A * ptraceRight M * A' := by
  rw [ptraceRight_mul_kronecker_one, ptraceRight_kronecker_one_mul]

/-- `tr ((A ⊗ 1) M) = tr (A · ptraceRight M)` -/
theorem trace_kronecker_one_mul (A : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M).trace = (A * ptraceRight M).trace := by
  rw [← ptraceRight_kronecker_one_mul, trace_ptraceRight]

end LocalRight

section LocalLeft

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem ptraceLeft_one_kronecker_mul (B : Matrix κ κ ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceLeft (((1 : Matrix ι ι ℂ) ⊗ₖ B) * M) = B * ptraceLeft M := by
  ext k l
  simp only [ptraceLeft_apply, one_kronecker_mul_apply]
  rw [Matrix.mul_apply]
  simp only [ptraceLeft_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ptraceLeft_mul_one_kronecker (M : Matrix (ι × κ) (ι × κ) ℂ) (B : Matrix κ κ ℂ) :
    ptraceLeft (M * ((1 : Matrix ι ι ℂ) ⊗ₖ B)) = ptraceLeft M * B := by
  ext k l
  simp only [ptraceLeft_apply, mul_one_kronecker_apply]
  rw [Matrix.mul_apply]
  simp only [ptraceLeft_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- `ptraceLeft ((1 ⊗ B) M (1 ⊗ B')) = B (ptraceLeft M) B'` -/
theorem ptraceLeft_one_kronecker_mul_mul (B B' : Matrix κ κ ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceLeft (((1 : Matrix ι ι ℂ) ⊗ₖ B) * M * ((1 : Matrix ι ι ℂ) ⊗ₖ B')) =
      B * ptraceLeft M * B' := by
  rw [ptraceLeft_mul_one_kronecker, ptraceLeft_one_kronecker_mul]

/-- `tr ((1 ⊗ B) M) = tr (B · ptraceLeft M)` -/
theorem trace_one_kronecker_mul (B : Matrix κ κ ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ B) * M).trace = (B * ptraceLeft M).trace := by
  rw [← ptraceLeft_one_kronecker_mul, trace_ptraceLeft]

end LocalLeft

section Cyclic

variable [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- cyclicity of the partial trace over the left factor for an operator on that factor -/
theorem ptraceLeft_kronecker_one_mul_comm (A : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceLeft ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M) = ptraceLeft (M * (A ⊗ₖ (1 : Matrix κ κ ℂ))) := by
  ext k l
  simp only [ptraceLeft_apply, kronecker_one_mul_apply, mul_kronecker_one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- the partial trace over the left factor is invariant under conjugation by `A ⊗ 1` when `A' A = 1` -/
theorem ptraceLeft_kronecker_one_conj {A A' : Matrix ι ι ℂ} [DecidableEq ι] (hA : A' * A = 1)
    (M : Matrix (ι × κ) (ι × κ) ℂ) :
    ptraceLeft ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * M * (A' ⊗ₖ (1 : Matrix κ κ ℂ))) = ptraceLeft M := by
  rw [Matrix.mul_assoc, ptraceLeft_kronecker_one_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hA, Matrix.one_kronecker_one, Matrix.mul_one]

end Cyclic

end Rqc
