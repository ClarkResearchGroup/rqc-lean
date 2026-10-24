import RqcLean.Matrix.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The bicommutant theorem for unital *-closed subspaces of square matrices

A subspace `B` of `Matrix ι ι ℂ` (finite `ι`) that contains `1` and is closed under products and `star` equals its
bicommutant: every matrix that commutes with everything commuting with `B` lies in `B`.  (Finite-dimensional
von Neumann bicommutant theorem.)

Proof: let `P` be the orthogonal projection of `Matrix ι ι ℂ` onto `B` for the Hilbert–Schmidt inner product
`⟪M, N⟫ = tr (Mᴴ N)`.  `B` is invariant under left multiplication by `B` and (being `star`-closed) so is its
orthogonal complement, hence `P (b * M) = b * P M` for `b ∈ B`.  Reading a linear map of `Matrix ι ι ℂ` column by
column, a map commuting with every left multiplication by `b ∈ B` has all its blocks in the commutant of `B`, so it
also commutes with left multiplication by any `x` of the bicommutant; therefore `x = x * P 1 = P x ∈ B`.

Matrices carry no inner product instance, so the projection is taken in `EuclideanSpace ℂ (ι × ι)` and transported
along the vectorisation `vecE`.

## Main results

* `commutant`: the commutant of a set of matrices (`commutant_eq_centralizer`: it is Mathlib's `Set.centralizer`);
* `mem_of_mem_bicommutant` (**bicommutant theorem**);
* `vecE`, `inner_vecE`: vectorisation `Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι)`, under which the inner
  product is `⟪vecE M, vecE N⟫ = tr (Mᴴ N)`;
* `exists_leftMul_projection`: for `B` closed under products and `star`, a linear projection of `Matrix ι ι ℂ` onto
  `B` that is a left `B`-module map;
* `colBlock`, `apply_eq_sum_colBlock`, `colBlock_mem_commutant`, `map_mul_of_mem_bicommutant`: a linear map commuting
  with left multiplication by a set `S` commutes with left multiplication by the bicommutant of `S`.
-/

open Matrix

namespace Rqc

variable {ι : Type*}

/-- vectorisation of a square matrix into `EuclideanSpace ℂ (ι × ι)` -/
noncomputable def vecE : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun M := WithLp.toLp 2 (fun p => M p.1 p.2)
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem vecE_apply (M : Matrix ι ι ℂ) (p : ι × ι) : (vecE M).ofLp p = M p.1 p.2 := rfl

variable [Fintype ι]

/-- the Hilbert–Schmidt inner product on `EuclideanSpace ℂ (ι × ι)` is `tr (Mᴴ N)` -/
theorem inner_vecE (M N : Matrix ι ι ℂ) : inner ℂ (vecE M) (vecE N) = (Mᴴ * N).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type, vecE_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

variable [DecidableEq ι]

/-- the commutant `{Y | ∀ X ∈ S, X * Y = Y * X}` of a set of square matrices -/
def commutant (S : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) := {Y | ∀ X ∈ S, X * Y = Y * X}

omit [DecidableEq ι] in
/-- the commutant is Mathlib's centralizer, so the API of `Set.centralizer` applies -/
theorem commutant_eq_centralizer (S : Set (Matrix ι ι ℂ)) : commutant S = Set.centralizer S := rfl

omit [DecidableEq ι] in
/-- the orthogonal projection onto a subspace `B` that is closed under products and `star` is a left `B`-module map:
a linear map `Φ` of `Matrix ι ι ℂ` onto `B`, the identity on `B`, with `Φ (b * M) = b * Φ M` for `b ∈ B`. -/
theorem exists_leftMul_projection (B : Submodule ℂ (Matrix ι ι ℂ))
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (hstar : ∀ a ∈ B, star a ∈ B) :
    ∃ Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ M, Φ M ∈ B) ∧ (∀ b ∈ B, Φ b = b) ∧
      ∀ b ∈ B, ∀ M, Φ (b * M) = b * Φ M := by
  classical
  let K : Submodule ℂ (EuclideanSpace ℂ (ι × ι)) := B.map (vecE (ι := ι)).toLinearMap
  have hK : ∀ x, x ∈ K ↔ vecE.symm x ∈ B := fun x => Submodule.mem_map_equiv B
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    (vecE (ι := ι)).symm.toLinearMap ∘ₗ (K.starProjection : _ →ₗ[ℂ] _) ∘ₗ (vecE (ι := ι)).toLinearMap
  have hΦ : ∀ M, vecE (Φ M) = K.starProjection (vecE M) := fun M => by
    simp [Φ]
  have hmem : ∀ M, Φ M ∈ B := fun M => by
    have := (hK _).1 (K.starProjection_apply_mem (vecE M))
    simpa [Φ] using this
  refine ⟨Φ, hmem, fun b hb => ?_, fun b hb M => ?_⟩
  · apply vecE.injective
    rw [hΦ]
    exact Submodule.starProjection_eq_self_iff.2 ((hK _).2 (by simpa using hb))
  · apply vecE.injective
    rw [hΦ]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hK _).2 ?_) fun w hw => ?_
    · simpa using hmul b hb _ (hmem M)
    · obtain ⟨a, rfl⟩ := vecE.surjective w
      have ha : a ∈ B := by simpa using (hK _).1 hw
      have hba : vecE (star b * a) ∈ K := (hK _).2 (by simpa using hmul _ (hstar b hb) a ha)
      have h0 := K.starProjection_inner_eq_zero (vecE M) _ hba
      rw [← hΦ, ← map_sub, inner_vecE] at h0
      rw [← map_sub, inner_vecE, ← mul_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← h0,
        Matrix.star_eq_conjTranspose]

/-- the `(l, j)` block of a linear map `Φ` of `Matrix ι ι ℂ`, read column by column:
`colBlock Φ l j *ᵥ v` is column `l` of `Φ` applied to `v` placed in column `j` -/
def colBlock (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (l j : ι) : Matrix ι ι ℂ :=
  Matrix.of fun r s => Φ (Matrix.single s j 1) r l

/-- reading a linear map `Φ` of `Matrix ι ι ℂ` through its column blocks: `Φ M r l = Σⱼ (Φ_{lj} * M) r j` -/
theorem apply_eq_sum_colBlock (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (M : Matrix ι ι ℂ) (r l : ι) :
    Φ M r l = ∑ j, (colBlock Φ l j * M) r j := by
  have hM : M = ∑ s, ∑ j, M s j • Matrix.single s j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp
  conv_lhs => rw [hM]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp [colBlock, Matrix.mul_apply, mul_comm]

/-- if `Φ` commutes with left multiplication by every element of `S`, all its column blocks lie in the commutant
of `S` -/
theorem colBlock_mem_commutant (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Set (Matrix ι ι ℂ))
    (h : ∀ b ∈ S, ∀ M, Φ (b * M) = b * Φ M) (l j : ι) : colBlock Φ l j ∈ commutant S := by
  intro b hb
  ext r s
  have h1 : (b * colBlock Φ l j) r s = Φ (b * Matrix.single s j 1) r l := by
    rw [h b hb]; simp [colBlock, Matrix.mul_apply]
  rw [h1, apply_eq_sum_colBlock, Finset.sum_eq_single j]
  · rw [← Matrix.mul_assoc]; simp
  · intro j' _ hj'; rw [← Matrix.mul_assoc]; simp [hj']
  · simp

/-- a linear map `Φ` of `Matrix ι ι ℂ` commuting with left multiplication by every element of `S` also
commutes with left multiplication by every element of the bicommutant of `S` -/
theorem map_mul_of_mem_bicommutant (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Set (Matrix ι ι ℂ))
    (h : ∀ b ∈ S, ∀ M, Φ (b * M) = b * Φ M) {x : Matrix ι ι ℂ} (hx : x ∈ commutant (commutant S))
    (M : Matrix ι ι ℂ) : Φ (x * M) = x * Φ M := by
  ext r l
  rw [apply_eq_sum_colBlock]
  have h2 : ∀ j, colBlock Φ l j * (x * M) = x * (colBlock Φ l j * M) := fun j => by
    rw [← Matrix.mul_assoc, hx _ (colBlock_mem_commutant Φ S h l j), Matrix.mul_assoc]
  have h3 : ∀ j, (colBlock Φ l j * (x * M)) r j = ∑ u, x r u * (colBlock Φ l j * M) u j := fun j => by
    rw [h2 j, Matrix.mul_apply]
  have h4 : (x * Φ M) r l = ∑ u, x r u * Φ M u l := Matrix.mul_apply
  rw [h4]
  simp only [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [apply_eq_sum_colBlock Φ M u l, Finset.mul_sum]

/-- **Bicommutant theorem.**  A subspace of `Matrix ι ι ℂ` containing `1` and closed under products and `star`
contains every matrix commuting with its commutant. -/
theorem mem_of_mem_bicommutant (B : Submodule ℂ (Matrix ι ι ℂ)) (h1 : (1 : Matrix ι ι ℂ) ∈ B)
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (hstar : ∀ a ∈ B, star a ∈ B) {x : Matrix ι ι ℂ}
    (hx : x ∈ commutant (commutant (B : Set (Matrix ι ι ℂ)))) : x ∈ B := by
  obtain ⟨Φ, hmem, hid, hmod⟩ := exists_leftMul_projection B hmul hstar
  have := map_mul_of_mem_bicommutant Φ (B : Set (Matrix ι ι ℂ)) (fun b hb => hmod b hb) hx 1
  rw [Matrix.mul_one, hid 1 h1, Matrix.mul_one] at this
  exact this ▸ hmem x

end Rqc
