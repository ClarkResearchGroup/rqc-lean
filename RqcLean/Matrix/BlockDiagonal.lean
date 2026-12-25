import RqcLean.Haar.GroupTwirl
import RqcLean.Matrix.Adjoint
import RqcLean.Matrix.Functions.SquareRoot
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Instances.Matrix

/-!
# Block-diagonal matrices

Matrices on a direct sum `Σ x, K x` of finite index types.

## Main definitions

* `blockIncl K x`: the inclusion of the block `x` into the direct sum;
* `sigmaRep π`: the direct sum of the unitary representations `π x`.

## Main results

* `blockDiagonal'_mul_blockIncl`, `blockDiagonal'_eq_sum_incl`: `M ι_x = ι_x M_x` and `M = Σ_x ι_x M_x ι_x†`;
* `posSemidef_blockDiag`, `msqrt_blockDiagonal'`: positivity and the square root are taken block by block;
* `blockDiagonal'_mul_apply`: the entries of a product with a block-diagonal matrix.

The pinching onto the blocks is `blockPinch_eq_blockDiagonal'` in `RqcLean/Entropy/Pinching/Reassembly.lean`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

section Blocks

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : κ → Type*} [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]

/-- The inclusion of the block `x` into the direct sum. -/
def blockIncl (K : κ → Type*) [∀ x, DecidableEq (K x)] (x : κ) : Matrix (Σ y, K y) (K x) ℂ := (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ).submatrix id (Sigma.mk x)

theorem mul_blockIncl {l : Type*} [Fintype l] (A : Matrix l (Σ y, K y) ℂ) (x : κ) :
    A * blockIncl K x = A.submatrix id (Sigma.mk x) := by
  ext i j
  simp only [blockIncl, mul_apply, submatrix_apply, id, one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem blockDiagonal'_mul_blockIncl (M : ∀ x, Matrix (K x) (K x) ℂ) (x : κ) :
    blockDiagonal' M * blockIncl K x = blockIncl K x * M x := by
  ext ⟨y, i⟩ j
  rw [mul_blockIncl]
  have h : (blockIncl K x * M x : Matrix (Σ y, K y) (K x) ℂ) ⟨y, i⟩ j =
      ∑ a, (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨y, i⟩ ⟨x, a⟩ * M x a j := rfl
  rw [h, submatrix_apply, id]
  by_cases hyx : y = x
  · subst hyx
    rw [blockDiagonal'_apply_eq, Finset.sum_eq_single i]
    · rw [one_apply_eq, one_mul]
    · intro a _ ha
      rw [one_apply_ne (fun e => ha (eq_of_heq (Sigma.mk.inj e).2).symm), zero_mul]
    · simp
  · rw [blockDiagonal'_apply_ne _ _ _ hyx, Finset.sum_eq_zero]
    intro a _
    rw [one_apply_ne (fun e => hyx (Sigma.mk.inj e).1), zero_mul]

theorem blockDiagonal'_eq_sum_incl (M : ∀ x, Matrix (K x) (K x) ℂ) :
    blockDiagonal' M = ∑ x, blockIncl K x * M x * (blockIncl K x)ᴴ := by
  have h1 : ∑ x, blockIncl K x * (blockIncl K x)ᴴ = 1 := by
    ext ⟨y, i⟩ ⟨z, j⟩
    have h : ∀ x, (blockIncl K x * (blockIncl K x)ᴴ) ⟨y, i⟩ ⟨z, j⟩ =
        ∑ a, (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨y, i⟩ ⟨x, a⟩ *
          star ((1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨z, j⟩ ⟨x, a⟩) := fun x => rfl
    rw [Matrix.sum_apply]
    simp only [h]
    rw [← Fintype.sum_sigma' (fun x a => (1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨y, i⟩ ⟨x, a⟩ *
          star ((1 : Matrix (Σ y, K y) (Σ y, K y) ℂ) ⟨z, j⟩ ⟨x, a⟩)), Finset.sum_eq_single ⟨y, i⟩]
    · rw [one_apply_eq, one_mul, one_apply, one_apply]
      by_cases e : (⟨y, i⟩ : Σ y, K y) = ⟨z, j⟩
      · rw [ite_eq_left e, ite_eq_left e.symm, star_one]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), star_zero]
    · intro a _ ha
      rw [one_apply_ne ha.symm, zero_mul]
    · simp
  conv_lhs => rw [← Matrix.mul_one (blockDiagonal' M), ← h1, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Matrix.mul_assoc, blockDiagonal'_mul_blockIncl]

theorem posSemidef_blockDiag {M : ∀ x, Matrix (K x) (K x) ℂ} (hM : ∀ x, (M x).PosSemidef) :
    (blockDiagonal' M).PosSemidef := by
  rw [blockDiagonal'_eq_sum_incl]
  exact posSemidef_sum _ fun x _ => (hM x).mul_mul_conjTranspose_same _

theorem msqrt_blockDiagonal' {M : ∀ x, Matrix (K x) (K x) ℂ} (hM : ∀ x, (M x).PosSemidef) :
    Rqc.msqrt (blockDiagonal' M) = blockDiagonal' fun x => Rqc.msqrt (M x) := by
  refine msqrt_eq_of_sq (posSemidef_blockDiag fun x => Rqc.msqrt_posSemidef (hM x)) ?_
  rw [← blockDiagonal'_mul]
  exact congrArg _ (funext fun x => Rqc.msqrt_mul_msqrt_of_posSemidef (hM x))

/-- The direct sum of representations. -/
def sigmaRep {G : Type*} [Group G] [TopologicalSpace G] (π : ∀ x, G →ₜ* unitaryGroup (K x) ℂ) :
    G →ₜ* unitaryGroup (Σ y, K y) ℂ where
  toFun g := ⟨blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ), by
    rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one]
    exact congrArg _ (funext fun x => mem_unitaryGroup_iff'.1 (π x g).2)⟩
  map_one' := Subtype.ext (by
    change (blockDiagonal' fun x => (π x 1 : Matrix (K x) (K x) ℂ)) = 1
    simp only [map_one, OneMemClass.coe_one]
    exact blockDiagonal'_one)
  map_mul' g h := Subtype.ext (by
    change (blockDiagonal' fun x => (π x (g * h) : Matrix (K x) (K x) ℂ)) =
      (blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ)) *
        blockDiagonal' fun x => (π x h : Matrix (K x) (K x) ℂ)
    rw [← blockDiagonal'_mul]
    simp only [map_mul, Submonoid.coe_mul])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.matrix_blockDiagonal' (continuous_pi fun x => Rqc.continuous_rep (π x))

theorem coe_sigmaRep {G : Type*} [Group G] [TopologicalSpace G] (π : ∀ x, G →ₜ* unitaryGroup (K x) ℂ)
    (g : G) : (sigmaRep π g : Matrix (Σ y, K y) (Σ y, K y) ℂ) =
      blockDiagonal' fun x => (π x g : Matrix (K x) (K x) ℂ) := rfl

omit [(x : κ) → DecidableEq (K x)] in
theorem blockDiagonal'_mul_apply {l : Type*} (M : ∀ x, Matrix (K x) (K x) ℂ) (N : Matrix (Σ y, K y) l ℂ) (x : κ)
    (s : K x) (c : l) :
    (blockDiagonal' M * N) ⟨x, s⟩ c = ∑ t, M x s t * N ⟨x, t⟩ c := by
  rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single x]
  · simp only [blockDiagonal'_apply_eq]
  · intro z _ hz
    simp [blockDiagonal'_apply_ne _ _ _ hz.symm]
  · simp

end Blocks

end StrongKDesign
