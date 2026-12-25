import RqcLean.Channel.CondExp
import RqcLean.Haar.Weingarten.AllDegrees

/-!
# The commutant of `U^{⊗p} ⊗ Ū^{⊗p'}` via partial transpose

For the mixed tensor power `U ↦ U^{⊗p} ⊗ Ū^{⊗p'}` of `U(d)` (`mixedRep d p p'`, on the index type
`Idx d p × Idx d p'`), the partial transpose `ptrans` on the second (conjugate) factor turns its commutant into the
ordinary commutant of `U^{⊗(p+p')}`, which is spanned by the permutation operators (first fundamental theorem,
`inCommutant_iff_mem_span`). The commutant of the mixed tensor power is therefore spanned by the partially
transposed permutation operators `mixedPermOp d σ`, indexed by permutations `σ` of `Fin p ⊕ Fin p'`
(the walled Brauer operators):

  `mixedPermOp d σ (a, b) (a', b') = [Sum.elim a' b = Sum.elim a b' ∘ σ]`.

A permutation either preserves the wall, `σ = σ₁ ⊕ σ₂`, and then `mixedPermOp d σ = P_{σ₁} ⊗ P_{σ₂⁻¹}` is an
operator of the independent commutant (that of `U^{⊗p} ⊗ V̄^{⊗p'}`), or it crosses the wall in both directions.

**Crossing fact** (Eisert's notes, §5.2). With the pair operators `pairOp d i j = d · Ω_{ij}` (`Ω_{ij}` the projector
onto the maximally entangled vector of forward replica `i` and conjugate replica `j`, identity elsewhere;
`pairOp d i j` is itself the walled Brauer operator of the transposition `(inl i, inr j)`), a crossing operator
satisfies `pairOp d i j * mixedPermOp d σ = d • mixedPermOp d σ` for some `i, j` (its range lies in `ran Ω_{ij}`),
and symmetrically on the right. Hence every matrix `Q` with `Q * pairOp d i j = 0` for all `i, j` (for example
the projector onto the common kernel of the `Ω_{ij}`) annihilates every crossing operator, and on such `Q`
the mixed commutant compresses to the independent one.

## Main results

* `ptrans_kron_mul_mul_kron`: `ptrans ((A ⊗ B) X (C ⊗ D)) = (A ⊗ Dᵀ) (ptrans X) (C ⊗ Bᵀ)`;
* `inRepCommutant_mixedRep_iff`: `X` commutes with `mixedRep d p p'` iff the reindexed partial transpose of `X`
  is in the commutant of `U^{⊗(p+p')}`;
* `inRepCommutant_mixedRep_iff_mem_span`: the mixed commutant is the span of the `mixedPermOp d σ`;
* `mixedPermOp_sumCongr`: `mixedPermOp d (σ₁ ⊕ σ₂) = permOp d σ₁ ⊗ permOp d σ₂⁻¹`;
* `eq_sumCongr_or_crosses`: every `σ` preserves the wall or crosses it in both directions;
* `pairOp_mul_mixedPermOp`, `mixedPermOp_mul_pairOp` (the crossing fact), `pairOp_mul_pairOp`;
* `exists_add_of_inRepCommutant_mixedRep`: every element of the mixed commutant is `Y + Z` with `Y` in the span of
  the `permOp d σ₁ ⊗ permOp d σ₂` (the independent commutant) and `Z` in the span of the crossing operators;
* `mul_eq_zero_of_mem_span_crossing`, `eq_zero_mul_of_mem_span_crossing`: `Q Z = 0` if `Q * pairOp = 0` for all
  pairs, and `Z Q = 0` if `pairOp * Q = 0` for all pairs;
* `exists_compress_eq`: for such `Q`, every `X` in the mixed commutant has `Y` in the independent commutant with
  `Q X = Q Y` and `X Q = Y Q`;
* `kron_permOp_mul_mixedPermOp`: `(P_{σ₁} ⊗ P_{σ₂}) M_τ = M_{ρτρ⁻¹} (P_{σ₁} ⊗ P_{σ₂})`, `ρ = σ₁ ⊕ σ₂`;
* the projector onto the common kernel, `pairKerProj d p p' = cfc 1_{0} (pairSum d p p')` (`Q` of the notes):
  `isHermitian_pairKerProj`, `pairKerProj_mul_self`, `pairKerProj_mul_pairOp`, `pairOp_mul_pairKerProj`,
  `pairKerProj_inRepCommutant` (`Q ∈ A`), `commute_pairKerProj_of_mem_indepSpan` (`Q` commutes with `B`),
  `commute_pairKerProj_of_inRepCommutant` (`Q ∈ Z(A)`), `exists_pairKerProj_compress` (`Q A Q = Q B Q`): these are
  the two statements of (5.9) in Eisert's notes;
* `one_sub_pairKerProj_eq_mul`: `1 − Q = S⁻¹ S` (`S = pairSum`, `S⁻¹ = cfc (·)⁻¹ S` the inverse on the support);
* `sumElim_eq_comp_swap_iff`, `sumElim_comp_injective_iff`: the entry condition of the walled Brauer operator of the
  transposition `(inl i, inr j)`, and its invariance under an injective relabelling of the alphabet.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace Rqc.Weingarten

/-! ## Partial transpose on the second tensor factor -/

section PartialTranspose

variable {R α β : Type*}

/-- The partial transpose on the second tensor factor: `ptrans X (a, b) (a', b') = X (a, b') (a', b)`. -/
def ptrans (X : Matrix (α × β) (α × β) R) : Matrix (α × β) (α × β) R :=
  Matrix.of fun x y => X (x.1, y.2) (y.1, x.2)

@[simp] theorem ptrans_apply (X : Matrix (α × β) (α × β) R) (a : α) (b : β) (a' : α) (b' : β) :
    ptrans X (a, b) (a', b') = X (a, b') (a', b) := rfl

@[simp] theorem ptrans_ptrans (X : Matrix (α × β) (α × β) R) : ptrans (ptrans X) = X := by
  ext ⟨a, b⟩ ⟨a', b'⟩; rfl

/-- The partial transpose as a linear equivalence (an involution). -/
def ptransₗ [Semiring R] : Matrix (α × β) (α × β) R ≃ₗ[R] Matrix (α × β) (α × β) R where
  toFun := ptrans
  invFun := ptrans
  map_add' X Y := by ext ⟨a, b⟩ ⟨a', b'⟩; rfl
  map_smul' c X := by ext ⟨a, b⟩ ⟨a', b'⟩; rfl
  left_inv := ptrans_ptrans
  right_inv := ptrans_ptrans

@[simp] theorem ptransₗ_apply [Semiring R] (X : Matrix (α × β) (α × β) R) : ptransₗ X = ptrans X := rfl

@[simp] theorem ptransₗ_symm [Semiring R] :
    (ptransₗ : Matrix (α × β) (α × β) R ≃ₗ[R] Matrix (α × β) (α × β) R).symm = ptransₗ := rfl

/-- The partial transpose of a product with Kronecker products on both sides:
`ptrans ((A ⊗ B) X (C ⊗ D)) = (A ⊗ Dᵀ) (ptrans X) (C ⊗ Bᵀ)`. -/
theorem ptrans_kron_mul_mul_kron [CommSemiring R] [Fintype α] [Fintype β] (A C : Matrix α α R)
    (B D : Matrix β β R) (X : Matrix (α × β) (α × β) R) :
    ptrans ((A ⊗ₖ B) * X * (C ⊗ₖ D)) = (A ⊗ₖ Dᵀ) * ptrans X * (C ⊗ₖ Bᵀ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [ptrans_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => ?_
  ring

end PartialTranspose

/-! ## Commutation through the partial transpose -/

section Commute

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- If `Bᵀ C = C Bᵀ = 1`, then `X` commutes with `A ⊗ B` iff `ptrans X` commutes with `A ⊗ C`. -/
theorem kron_mul_comm_iff_ptrans (A : Matrix α α ℂ) {B C : Matrix β β ℂ} (h1 : Bᵀ * C = 1) (h2 : C * Bᵀ = 1)
    (X : Matrix (α × β) (α × β) ℂ) :
    (A ⊗ₖ B) * X = X * (A ⊗ₖ B) ↔ (A ⊗ₖ C) * ptrans X = ptrans X * (A ⊗ₖ C) := by
  -- the commutation, partially transposed
  have key : (A ⊗ₖ B) * X = X * (A ⊗ₖ B) ↔
      (A ⊗ₖ 1) * ptrans X * (1 ⊗ₖ Bᵀ) = (1 ⊗ₖ Bᵀ) * ptrans X * (A ⊗ₖ 1) := by
    have e1 : ptrans ((A ⊗ₖ B) * X * (1 ⊗ₖ 1)) = (A ⊗ₖ 1) * ptrans X * (1 ⊗ₖ Bᵀ) := by
      rw [ptrans_kron_mul_mul_kron, transpose_one]
    have e2 : ptrans ((1 ⊗ₖ 1) * X * (A ⊗ₖ B)) = (1 ⊗ₖ Bᵀ) * ptrans X * (A ⊗ₖ 1) := by
      rw [ptrans_kron_mul_mul_kron, transpose_one]
    rw [← e1, ← e2, one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
    exact ⟨fun h => by rw [h], fun h => by simpa using congrArg ptrans h⟩
  rw [key]
  set Y := ptrans X
  have e1 : ((1 : Matrix α α ℂ) ⊗ₖ C) * (A ⊗ₖ (1 : Matrix β β ℂ)) = A ⊗ₖ C := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix α α ℂ) ⊗ₖ Bᵀ) * ((1 : Matrix α α ℂ) ⊗ₖ C) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, h1, one_kronecker_one]
  have e3 : ((1 : Matrix α α ℂ) ⊗ₖ C) * ((1 : Matrix α α ℂ) ⊗ₖ Bᵀ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, h2, one_kronecker_one]
  have e4 : (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ C) = A ⊗ₖ C := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have e5 : ((1 : Matrix α α ℂ) ⊗ₖ Bᵀ) * (A ⊗ₖ C) = A ⊗ₖ (1 : Matrix β β ℂ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, h1]
  have e6 : (A ⊗ₖ C) * ((1 : Matrix α α ℂ) ⊗ₖ Bᵀ) = A ⊗ₖ (1 : Matrix β β ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, h2]
  constructor
  · intro h
    calc (A ⊗ₖ C) * Y = ((1 ⊗ₖ C) * (A ⊗ₖ 1)) * Y * ((1 ⊗ₖ Bᵀ) * (1 ⊗ₖ C)) := by
          rw [e1, e2, Matrix.mul_one]
      _ = (1 ⊗ₖ C) * ((A ⊗ₖ 1) * Y * (1 ⊗ₖ Bᵀ)) * (1 ⊗ₖ C) := by simp only [Matrix.mul_assoc]
      _ = (1 ⊗ₖ C) * ((1 ⊗ₖ Bᵀ) * Y * (A ⊗ₖ 1)) * (1 ⊗ₖ C) := by rw [h]
      _ = ((1 ⊗ₖ C) * (1 ⊗ₖ Bᵀ)) * Y * ((A ⊗ₖ 1) * (1 ⊗ₖ C)) := by simp only [Matrix.mul_assoc]
      _ = Y * (A ⊗ₖ C) := by rw [e3, e4, Matrix.one_mul]
  · intro h
    calc (A ⊗ₖ 1) * Y * (1 ⊗ₖ Bᵀ) = ((1 ⊗ₖ Bᵀ) * (A ⊗ₖ C)) * Y * (1 ⊗ₖ Bᵀ) := by rw [e5]
      _ = (1 ⊗ₖ Bᵀ) * ((A ⊗ₖ C) * Y) * (1 ⊗ₖ Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = (1 ⊗ₖ Bᵀ) * (Y * (A ⊗ₖ C)) * (1 ⊗ₖ Bᵀ) := by rw [h]
      _ = (1 ⊗ₖ Bᵀ) * Y * ((A ⊗ₖ C) * (1 ⊗ₖ Bᵀ)) := by simp only [Matrix.mul_assoc]
      _ = (1 ⊗ₖ Bᵀ) * Y * (A ⊗ₖ 1) := by rw [e6]

end Commute

/-! ## The mixed commutant and the ordinary commutant of `U^{⊗(p+p')}` -/

section Mixed

variable {d p p' : ℕ}

/-- The identification `Idx d p × Idx d p' ≃ Idx d (p + p')` (concatenation of the two index strings). -/
def mixIdx (d p p' : ℕ) : Idx d p × Idx d p' ≃ Idx d (p + p') :=
  (Equiv.sumArrowEquivProdArrow (Fin p) (Fin p') (Fin d)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

theorem mixIdx_apply (a : Idx d p) (b : Idx d p') :
    mixIdx d p p' (a, b) = Sum.elim a b ∘ finSumFinEquiv.symm := rfl

/-- `U^{⊗(p+p')}`, reindexed by `mixIdx`, is `U^{⊗p} ⊗ U^{⊗p'}`. -/
theorem tpow_submatrix_mixIdx (A : Matrix (Fin d) (Fin d) ℂ) :
    (tpow (p + p') A).submatrix (mixIdx d p p') (mixIdx d p p') = tpow p A ⊗ₖ tpow p' A := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, mixIdx_apply, tpow_apply, kroneckerMap_apply]
  rw [← Equiv.prod_comp finSumFinEquiv]
  simp [Fintype.prod_sum_type]

theorem reindex_kron_tpow (A : Matrix (Fin d) (Fin d) ℂ) :
    reindex (mixIdx d p p') (mixIdx d p p') (tpow p A ⊗ₖ tpow p' A) = tpow (p + p') A := by
  rw [← tpow_submatrix_mixIdx, reindex_apply, submatrix_submatrix]
  simp

/-- **Mixed commutant via partial transpose.** `X` commutes with `U^{⊗p} ⊗ Ū^{⊗p'}` for every `U` iff the partial
transpose of `X` (on the conjugate factor), reindexed to `Idx d (p + p')`, commutes with `U^{⊗(p+p')}`. -/
theorem inRepCommutant_mixedRep_iff (X : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) :
    InRepCommutant (mixedRep d p p') X ↔
      InCommutant d (p + p') (reindex (mixIdx d p p') (mixIdx d p p') (ptrans X)) := by
  refine forall_congr' fun U => ?_
  have hB1 : ((tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ))ᵀ
      = (tpow p' (U : Matrix (Fin d) (Fin d) ℂ))ᴴ := rfl
  have hc1 : ((tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ))ᵀ
      * tpow p' (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by rw [hB1, conjTranspose_tpow_mul_tpow]
  have hc2 : tpow p' (U : Matrix (Fin d) (Fin d) ℂ)
      * ((tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ))ᵀ = 1 := by
    rw [hB1, tpow_mul_conjTranspose_tpow]
  have hrep : ((mixedRep d p p' U : Matrix.unitaryGroup _ ℂ) : Matrix (Idx d p × Idx d p') _ ℂ)
      = tpow p (U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (tpow p' (U : Matrix (Fin d) (Fin d) ℂ)).map (starRingEnd ℂ) :=
    rfl
  rw [hrep, kron_mul_comm_iff_ptrans _ hc1 hc2, ← reindex_kron_tpow (p := p) (p' := p')]
  have hmul : ∀ M N : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ,
      reindex (mixIdx d p p') (mixIdx d p p') (M * N)
        = reindex (mixIdx d p p') (mixIdx d p p') M * reindex (mixIdx d p p') (mixIdx d p p') N :=
    fun M N => by
      simpa only [coe_reindexAlgEquiv] using map_mul (reindexAlgEquiv ℂ ℂ (mixIdx d p p')) M N
  rw [← hmul, ← hmul]
  exact (reindex (mixIdx d p p') (mixIdx d p p')).injective.eq_iff.symm

/-- The walled Brauer operator of a permutation `σ` of `Fin p ⊕ Fin p'` on `Idx d p × Idx d p'`:
`mixedPermOp d σ (a, b) (a', b') = 1` iff `Sum.elim a' b = Sum.elim a b' ∘ σ`. It is the partial transpose of the
permutation operator of `σ` (`ptrans_reindex_permOp`). -/
def mixedPermOp (d : ℕ) {p p' : ℕ} (σ : Equiv.Perm (Fin p ⊕ Fin p')) :
    Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ :=
  Matrix.of fun x y => if Sum.elim y.1 x.2 = Sum.elim x.1 y.2 ∘ σ then 1 else 0

theorem mixedPermOp_apply (σ : Equiv.Perm (Fin p ⊕ Fin p')) (a : Idx d p) (b : Idx d p') (a' : Idx d p)
    (b' : Idx d p') :
    mixedPermOp d σ (a, b) (a', b') = if Sum.elim a' b = Sum.elim a b' ∘ σ then 1 else 0 := rfl

/-- The partial transpose of a permutation operator of `Fin (p + p')`, reindexed, is a walled Brauer operator. -/
theorem ptrans_reindex_permOp (π : Equiv.Perm (Fin (p + p'))) :
    ptrans (reindex (mixIdx d p p').symm (mixIdx d p p').symm (permOp d π))
      = mixedPermOp d (finSumFinEquiv.symm.permCongr π) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [ptrans_apply, reindex_apply, Equiv.symm_symm, submatrix_apply, permOp_apply, mixIdx_apply,
    mixedPermOp_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext s
    have := congrFun h (finSumFinEquiv s)
    simpa [Equiv.permCongr_apply] using this
  · intro h
    funext m
    have := congrFun h (finSumFinEquiv.symm m)
    simpa [Equiv.permCongr_apply] using this

/-- **The mixed commutant is spanned by the walled Brauer operators** (every `d`, `p`, `p'`). -/
theorem inRepCommutant_mixedRep_iff_mem_span (X : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) :
    InRepCommutant (mixedRep d p p') X ↔ X ∈ Submodule.span ℂ (Set.range (mixedPermOp d (p := p) (p' := p'))) := by
  let L : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ ≃ₗ[ℂ] Matrix (Idx d (p + p')) (Idx d (p + p')) ℂ :=
    ptransₗ.trans (reindexLinearEquiv ℂ ℂ (mixIdx d p p') (mixIdx d p p'))
  have hL : ∀ M, L M = reindex (mixIdx d p p') (mixIdx d p p') (ptrans M) := fun _ => rfl
  have hLs : ∀ π : Equiv.Perm (Fin (p + p')), L.symm (permOp d π) = mixedPermOp d (finSumFinEquiv.symm.permCongr π) :=
    fun π => ptrans_reindex_permOp π
  rw [inRepCommutant_mixedRep_iff, ← hL, inCommutant_iff_mem_span]
  have : X ∈ (Submodule.span ℂ (Set.range (permOp d (k := p + p')))).map (L.symm : _ →ₗ[ℂ] _) ↔
      L X ∈ Submodule.span ℂ (Set.range (permOp d (k := p + p'))) := by
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
  rw [← this, Submodule.map_span, ← Set.range_comp]
  have hfun : (⇑(L.symm : _ →ₗ[ℂ] _) ∘ permOp d (k := p + p'))
      = mixedPermOp d ∘ ⇑(finSumFinEquiv.symm.permCongr : Equiv.Perm (Fin (p + p')) ≃ _) := by
    funext π; exact hLs π
  rw [hfun, (Equiv.surjective _).range_comp]

theorem mixedPermOp_inRepCommutant (σ : Equiv.Perm (Fin p ⊕ Fin p')) :
    InRepCommutant (mixedRep d p p') (mixedPermOp d σ) :=
  (inRepCommutant_mixedRep_iff_mem_span _).2 (Submodule.subset_span ⟨σ, rfl⟩)

/-- `(mixedPermOp d σ)ᴴ = mixedPermOp d σ⁻¹`. -/
theorem conjTranspose_mixedPermOp (σ : Equiv.Perm (Fin p ⊕ Fin p')) :
    (mixedPermOp d σ)ᴴ = mixedPermOp d σ⁻¹ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [conjTranspose_apply, mixedPermOp_apply, mixedPermOp_apply]
  have hiff : (Sum.elim a' b = Sum.elim a b' ∘ ⇑σ⁻¹) ↔ (Sum.elim a b' = Sum.elim a' b ∘ σ) := by
    rw [Equiv.Perm.inv_def, Equiv.eq_comp_symm, eq_comm]
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-! ## Wall-preserving permutations -/

/-- A wall-preserving permutation gives the Kronecker product of two permutation operators:
`mixedPermOp d (σ₁ ⊕ σ₂) = P_{σ₁} ⊗ P_{σ₂⁻¹}`. -/
theorem mixedPermOp_sumCongr (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) :
    mixedPermOp d (Equiv.sumCongr σ₁ σ₂) = permOp d σ₁ ⊗ₖ permOp d σ₂⁻¹ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [mixedPermOp_apply, kroneckerMap_apply, permOp_apply, permOp_apply]
  have hiff : Sum.elim a' b = Sum.elim a b' ∘ Equiv.sumCongr σ₁ σ₂ ↔ a' = a ∘ σ₁ ∧ b' = b ∘ ⇑σ₂⁻¹ := by
    constructor
    · intro h
      refine ⟨funext fun m => ?_, funext fun n => ?_⟩
      · simpa using congrFun h (Sum.inl m)
      · have := congrFun h (Sum.inr (σ₂⁻¹ n))
        simp only [Sum.elim_inr, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr] at this
        rw [show σ₂ (σ₂⁻¹ n) = n from σ₂.apply_symm_apply n] at this
        exact this.symm
    · rintro ⟨rfl, rfl⟩
      funext s
      cases s <;> simp
  rw [if_congr hiff rfl rfl]
  by_cases h1 : a' = a ∘ σ₁ <;> by_cases h2 : b' = b ∘ ⇑σ₂⁻¹ <;> simp [h1, h2]

/-- Each Kronecker product of permutation operators lies in the mixed commutant. -/
theorem kron_permOp_inRepCommutant (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) :
    InRepCommutant (mixedRep d p p') (permOp d σ₁ ⊗ₖ permOp d σ₂) := by
  have := mixedPermOp_inRepCommutant (d := d) (Equiv.sumCongr σ₁ σ₂⁻¹)
  rwa [mixedPermOp_sumCongr, inv_inv] at this

/-- A permutation of `Fin p ⊕ Fin p'` that is not of the form `σ₁ ⊕ σ₂` maps some conjugate slot to a forward
slot. -/
theorem exists_inr_eq_inl_of_ne_sumCongr {σ : Equiv.Perm (Fin p ⊕ Fin p')}
    (h : ∀ σ₁ σ₂, σ ≠ Equiv.sumCongr σ₁ σ₂) : ∃ i j, σ (Sum.inr j) = Sum.inl i := by
  by_contra hc
  push Not at hc
  have hr : Set.MapsTo σ (Set.range Sum.inr) (Set.range Sum.inr) := by
    rintro _ ⟨j, rfl⟩
    rcases hσ : σ (Sum.inr j) with i | j'
    · exact absurd hσ (hc i j)
    · exact ⟨j', rfl⟩
  obtain ⟨⟨σ₁, σ₂⟩, hs⟩ :=
    Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr σ).2 hr)
  exact h σ₁ σ₂ (by rw [← hs]; rfl)

/-- **Dichotomy.** A permutation of `Fin p ⊕ Fin p'` either preserves the wall (`σ = σ₁ ⊕ σ₂`) or crosses it in
both directions. -/
theorem eq_sumCongr_or_crosses (σ : Equiv.Perm (Fin p ⊕ Fin p')) :
    (∃ σ₁ σ₂, σ = Equiv.sumCongr σ₁ σ₂) ∨
      ((∃ i j, σ (Sum.inr j) = Sum.inl i) ∧ (∃ i j, σ (Sum.inl i) = Sum.inr j)) := by
  by_cases h : ∃ σ₁ σ₂, σ = Equiv.sumCongr σ₁ σ₂
  · exact Or.inl h
  · push Not at h
    refine Or.inr ⟨exists_inr_eq_inl_of_ne_sumCongr h, ?_⟩
    have h' : ∀ σ₁ σ₂, σ⁻¹ ≠ Equiv.sumCongr σ₁ σ₂ := fun σ₁ σ₂ he =>
      h σ₁⁻¹ σ₂⁻¹ (by rw [← inv_inv σ, he]; rfl)
    obtain ⟨i, j, hij⟩ := exists_inr_eq_inl_of_ne_sumCongr h'
    exact ⟨i, j, by rw [← hij]; exact σ.apply_symm_apply _⟩

/-! ## Pair operators and the crossing fact -/

/-- The (unnormalized) pair operator `pairOp d i j = d · Ω_{ij}`: the walled Brauer operator of the transposition
of forward slot `i` and conjugate slot `j`. Its entries are `1` iff `a i = b j`, `a' i = b' j` and the other
indices agree (`pairOp_apply`). -/
def pairOp (d : ℕ) {p p' : ℕ} (i : Fin p) (j : Fin p') : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ :=
  mixedPermOp d (Equiv.swap (Sum.inl i) (Sum.inr j))

theorem pairOp_inRepCommutant (i : Fin p) (j : Fin p') : InRepCommutant (mixedRep d p p') (pairOp d i j) :=
  mixedPermOp_inRepCommutant _

theorem conjTranspose_pairOp (i : Fin p) (j : Fin p') : (pairOp d i j)ᴴ = pairOp d i j := by
  rw [pairOp, conjTranspose_mixedPermOp, Equiv.swap_inv]

theorem isHermitian_pairOp (i : Fin p) (j : Fin p') : (pairOp d i j).IsHermitian := conjTranspose_pairOp i j

/-- Rows of a crossing operator vanish unless the paired indices agree. -/
theorem mixedPermOp_apply_eq_zero {σ : Equiv.Perm (Fin p ⊕ Fin p')} {i : Fin p} {j : Fin p'}
    (hσ : σ (Sum.inr j) = Sum.inl i) {a : Idx d p} {b : Idx d p'} (hab : a i ≠ b j)
    (y : Idx d p × Idx d p') : mixedPermOp d σ (a, b) y = 0 := by
  obtain ⟨a', b'⟩ := y
  rw [mixedPermOp_apply, ite_eq_right]
  intro h
  have := congrFun h (Sum.inr j)
  simp only [Sum.elim_inr, Function.comp_apply, hσ, Sum.elim_inl] at this
  exact hab this.symm

theorem sumElim_update_inr_of_ne {γ : Type*} (a' : Fin p → γ) (b : Fin p' → γ) (j : Fin p') (c : γ)
    {s : Fin p ⊕ Fin p'} (hs : s ≠ Sum.inr j) : Sum.elim a' (Function.update b j c) s = Sum.elim a' b s := by
  cases s with
  | inl m => rfl
  | inr n =>
    have hn : n ≠ j := fun h => hs (h ▸ rfl)
    simp [Function.update_of_ne hn]

theorem sumElim_update_inl_of_ne {γ : Type*} (a : Fin p → γ) (b' : Fin p' → γ) (i : Fin p) (c : γ)
    {s : Fin p ⊕ Fin p'} (hs : s ≠ Sum.inl i) : Sum.elim (Function.update a i c) b' s = Sum.elim a b' s := by
  cases s with
  | inl m =>
    have hm : m ≠ i := fun h => hs (h ▸ rfl)
    simp [Function.update_of_ne hm]
  | inr n => rfl

/-- For a crossing `σ` (`σ (inr j) = inl i`), the defining condition of `mixedPermOp d σ` at the row
`(update a i c, update b j c)` does not depend on `c`. -/
theorem crossing_cond_iff {σ : Equiv.Perm (Fin p ⊕ Fin p')} {i : Fin p} {j : Fin p'}
    (hσ : σ (Sum.inr j) = Sum.inl i) (a a' : Idx d p) (b b' : Idx d p') (c : Fin d) :
    Sum.elim a' (Function.update b j c) = Sum.elim (Function.update a i c) b' ∘ σ ↔
      ∀ s, s ≠ Sum.inr j → Sum.elim a' b s = Sum.elim a b' (σ s) := by
  have hne : ∀ s, s ≠ Sum.inr j → σ s ≠ Sum.inl i := fun s hs h => hs (σ.injective (h.trans hσ.symm))
  constructor
  · intro h s hs
    have := congrFun h s
    rwa [sumElim_update_inr_of_ne _ _ _ _ hs, Function.comp_apply,
      sumElim_update_inl_of_ne _ _ _ _ (hne s hs)] at this
  · intro h
    funext s
    by_cases hs : s = Sum.inr j
    · subst hs
      rw [Function.comp_apply, hσ, Sum.elim_inr, Sum.elim_inl, Function.update_self, Function.update_self]
    · rw [sumElim_update_inr_of_ne _ _ _ _ hs, Function.comp_apply,
        sumElim_update_inl_of_ne _ _ _ _ (hne s hs)]
      exact h s hs

theorem mixedPermOp_update_eq {σ : Equiv.Perm (Fin p ⊕ Fin p')} {i : Fin p} {j : Fin p'}
    (hσ : σ (Sum.inr j) = Sum.inl i) {a : Idx d p} {b : Idx d p'} (hab : a i = b j) (c : Fin d)
    (y : Idx d p × Idx d p') :
    mixedPermOp d σ (Function.update a i c, Function.update b j c) y = mixedPermOp d σ (a, b) y := by
  obtain ⟨a', b'⟩ := y
  have h0 : (a, b) = (Function.update a i (a i), Function.update b j (a i)) := by
    rw [Function.update_eq_self, hab, Function.update_eq_self]
  rw [h0, mixedPermOp_apply, mixedPermOp_apply]
  exact if_congr ((crossing_cond_iff hσ a a' b b' c).trans (crossing_cond_iff hσ a a' b b' (a i)).symm) rfl rfl

/-- The nonzero entries of the row `(a, b)` of `pairOp d i j` (when `a i = b j`) sit at the columns
`(update a i c, update b j c)`. -/
theorem pairOp_apply_update {i : Fin p} {j : Fin p'} {a : Idx d p} {b : Idx d p'} (hab : a i = b j) (c : Fin d) :
    pairOp d i j (a, b) (Function.update a i c, Function.update b j c) = 1 := by
  rw [pairOp, mixedPermOp_apply, ite_eq_left]
  funext s
  rcases s with m | n
  · by_cases hm : m = i
    · subst hm
      rw [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr, Function.update_self,
        Function.update_self]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (by simp), Sum.elim_inl,
        Sum.elim_inl, Function.update_of_ne hm]
  · by_cases hn : n = j
    · subst hn
      rw [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inr, Sum.elim_inl]
      exact hab.symm
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hn), Sum.elim_inr,
        Sum.elim_inr, Function.update_of_ne hn]

theorem pairOp_apply_eq_zero {i : Fin p} {j : Fin p'} {a : Idx d p} {b : Idx d p'}
    {z : Idx d p × Idx d p'} (hz : ∀ c, z ≠ (Function.update a i c, Function.update b j c)) :
    pairOp d i j (a, b) z = 0 := by
  obtain ⟨c', e'⟩ := z
  rw [pairOp, mixedPermOp_apply, ite_eq_right]
  intro h
  apply hz (c' i)
  have hl : ∀ m, m ≠ i → c' m = a m := fun m hm => by
    have := congrFun h (Sum.inl m)
    rwa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (by simp)] at this
  have hr : ∀ n, n ≠ j → b n = e' n := fun n hn => by
    have := congrFun h (Sum.inr n)
    rwa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hn)] at this
  have hi : c' i = e' j := by
    have := congrFun h (Sum.inl i)
    rwa [Function.comp_apply, Equiv.swap_apply_left] at this
  refine Prod.ext (funext fun m => ?_) (funext fun n => ?_)
  · show c' m = Function.update a i (c' i) m
    by_cases hm : m = i
    · subst hm; rw [Function.update_self]
    · rw [Function.update_of_ne hm]; exact hl m hm
  · show e' n = Function.update b j (c' i) n
    by_cases hn : n = j
    · subst hn; rw [Function.update_self, hi]
    · rw [Function.update_of_ne hn]; exact (hr n hn).symm

/-- The row `(a, b)` of `pairOp d i j * M`: zero unless `a i = b j`, and then the sum of the rows
`(update a i c, update b j c)` of `M`. -/
theorem pairOp_mul_apply (i : Fin p) (j : Fin p') (M : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ)
    (a : Idx d p) (b : Idx d p') (y : Idx d p × Idx d p') :
    (pairOp d i j * M) (a, b) y =
      if a i = b j then ∑ c, M (Function.update a i c, Function.update b j c) y else 0 := by
  have hσ : (Equiv.swap (Sum.inl i) (Sum.inr j) : Equiv.Perm (Fin p ⊕ Fin p')) (Sum.inr j) = Sum.inl i :=
    Equiv.swap_apply_right _ _
  rw [mul_apply]
  split_ifs with hab
  · let φ : Fin d → Idx d p × Idx d p' := fun c => (Function.update a i c, Function.update b j c)
    have hφ : Function.Injective φ := fun c c' h => by
      have := congrArg (fun z => z.1 i) h
      simpa [φ] using this
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ)), Finset.sum_image (fun c _ c' _ h => hφ h)]
    · exact Finset.sum_congr rfl fun c _ => by rw [pairOp_apply_update hab, one_mul]
    · intro z _ hz
      rw [pairOp_apply_eq_zero (fun c hc => hz (Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc.symm⟩)), zero_mul]
  · exact Finset.sum_eq_zero fun z _ => by
      rw [show pairOp d i j (a, b) z = 0 from mixedPermOp_apply_eq_zero hσ hab z, zero_mul]

/-- **Crossing fact (left).** If `σ` maps the conjugate slot `j` to the forward slot `i`, the range of
`mixedPermOp d σ` lies in the range of `Ω_{ij}`: `pairOp d i j * mixedPermOp d σ = d • mixedPermOp d σ`. -/
theorem pairOp_mul_mixedPermOp {σ : Equiv.Perm (Fin p ⊕ Fin p')} {i : Fin p} {j : Fin p'}
    (hσ : σ (Sum.inr j) = Sum.inl i) : pairOp d i j * mixedPermOp d σ = (d : ℂ) • mixedPermOp d σ := by
  ext ⟨a, b⟩ y
  rw [pairOp_mul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hab
  · simp only [mixedPermOp_update_eq hσ hab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [mixedPermOp_apply_eq_zero hσ hab, mul_zero]

/-- **Crossing fact (right).** If `σ` maps the forward slot `i` to the conjugate slot `j`, then
`mixedPermOp d σ * pairOp d i j = d • mixedPermOp d σ`. -/
theorem mixedPermOp_mul_pairOp {σ : Equiv.Perm (Fin p ⊕ Fin p')} {i : Fin p} {j : Fin p'}
    (hσ : σ (Sum.inl i) = Sum.inr j) : mixedPermOp d σ * pairOp d i j = (d : ℂ) • mixedPermOp d σ := by
  have hσ' : σ⁻¹ (Sum.inr j) = Sum.inl i := by rw [← hσ]; exact σ.symm_apply_apply _
  have h := congrArg conjTranspose (pairOp_mul_mixedPermOp (d := d) hσ')
  rw [conjTranspose_mul, conjTranspose_pairOp, conjTranspose_mixedPermOp, inv_inv, conjTranspose_smul,
    conjTranspose_mixedPermOp, inv_inv] at h
  simpa using h

/-- `pairOp d i j * pairOp d i j = d • pairOp d i j`, i.e. `Ω_{ij} = pairOp d i j / d` is a projector. -/
theorem pairOp_mul_pairOp (i : Fin p) (j : Fin p') : pairOp d i j * pairOp d i j = (d : ℂ) • pairOp d i j :=
  pairOp_mul_mixedPermOp (Equiv.swap_apply_right _ _)

/-! ## Compression of the mixed commutant to the independent one -/

/-- The independent commutant (that of `U^{⊗p} ⊗ V̄^{⊗p'}` for independent `U`, `V`): the span of the Kronecker
products of permutation operators. -/
def indepSpan (d p p' : ℕ) : Submodule ℂ (Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) :=
  Submodule.span ℂ (Set.range fun στ : Equiv.Perm (Fin p) × Equiv.Perm (Fin p') => permOp d στ.1 ⊗ₖ permOp d στ.2)

/-- The span of the walled Brauer operators of the wall-crossing permutations. -/
def crossingSpan (d p p' : ℕ) : Submodule ℂ (Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) :=
  Submodule.span ℂ (mixedPermOp d '' {σ | ∀ σ₁ σ₂, σ ≠ Equiv.sumCongr σ₁ σ₂})

/-- Every element of the mixed commutant is an element of the independent commutant plus a combination of
crossing operators. -/
theorem exists_add_of_inRepCommutant_mixedRep {X : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hX : InRepCommutant (mixedRep d p p') X) :
    ∃ Y ∈ indepSpan d p p', ∃ Z ∈ crossingSpan d p p', X = Y + Z := by
  rw [inRepCommutant_mixedRep_iff_mem_span] at hX
  have hle : Set.range (mixedPermOp d (p := p) (p' := p')) ⊆
      (Set.range fun στ : Equiv.Perm (Fin p) × Equiv.Perm (Fin p') => permOp d στ.1 ⊗ₖ permOp d στ.2) ∪
        mixedPermOp d '' {σ | ∀ σ₁ σ₂, σ ≠ Equiv.sumCongr σ₁ σ₂} := by
    rintro _ ⟨σ, rfl⟩
    by_cases h : ∃ σ₁ σ₂, σ = Equiv.sumCongr σ₁ σ₂
    · obtain ⟨σ₁, σ₂, rfl⟩ := h
      exact Or.inl ⟨(σ₁, σ₂⁻¹), (mixedPermOp_sumCongr σ₁ σ₂).symm⟩
    · push Not at h
      exact Or.inr ⟨σ, h, rfl⟩
  have hX' := Submodule.span_mono hle hX
  rw [Submodule.span_union, Submodule.mem_sup] at hX'
  obtain ⟨Y, hY, Z, hZ, h⟩ := hX'
  exact ⟨Y, hY, Z, hZ, h.symm⟩

/-- A matrix annihilated on the right by every pair operator annihilates every crossing combination:
`Q * pairOp d i j = 0` for all `i, j` implies `Q * Z = 0` for `Z ∈ crossingSpan`. -/
theorem mul_eq_zero_of_mem_span_crossing {Q : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hQ : ∀ i j, Q * pairOp d i j = 0) {Z : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hZ : Z ∈ crossingSpan d p p') : Q * Z = 0 := by
  have hle : crossingSpan d p p' ≤ LinearMap.ker (LinearMap.mulLeft ℂ Q) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨i, j, hij⟩ := exists_inr_eq_inl_of_ne_sumCongr hσ
    show Q * mixedPermOp d σ = 0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      ext ⟨a, _⟩
      exact (a i).elim0
    · have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
      have h := pairOp_mul_mixedPermOp (d := d) hij
      calc Q * mixedPermOp d σ = (d : ℂ)⁻¹ • (Q * (pairOp d i j * mixedPermOp d σ)) := by
            rw [h, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd', one_smul]
        _ = 0 := by rw [← Matrix.mul_assoc, hQ, Matrix.zero_mul, smul_zero]
  exact hle hZ

/-- A matrix annihilated on the left by every pair operator annihilates every crossing combination from the
right: `pairOp d i j * Q = 0` for all `i, j` implies `Z * Q = 0` for `Z ∈ crossingSpan`. -/
theorem eq_zero_mul_of_mem_span_crossing {Q : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hQ : ∀ i j, pairOp d i j * Q = 0) {Z : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hZ : Z ∈ crossingSpan d p p') : Z * Q = 0 := by
  have hle : crossingSpan d p p' ≤ LinearMap.ker (LinearMap.mulRight ℂ Q) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    have hσ' : ∀ σ₁ σ₂, σ⁻¹ ≠ Equiv.sumCongr σ₁ σ₂ := fun σ₁ σ₂ he =>
      hσ σ₁⁻¹ σ₂⁻¹ (by rw [← inv_inv σ, he]; rfl)
    obtain ⟨i, j, hij⟩ := exists_inr_eq_inl_of_ne_sumCongr hσ'
    have hij' : σ (Sum.inl i) = Sum.inr j := by rw [← hij]; exact σ.apply_symm_apply _
    show mixedPermOp d σ * Q = 0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      ext ⟨a, _⟩
      exact (a i).elim0
    · have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
      have h := mixedPermOp_mul_pairOp (d := d) hij'
      calc mixedPermOp d σ * Q = (d : ℂ)⁻¹ • (mixedPermOp d σ * pairOp d i j * Q) := by
            rw [h, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hd', one_smul]
        _ = 0 := by rw [Matrix.mul_assoc, hQ, Matrix.mul_zero, smul_zero]
  exact hle hZ

/-- **Compression of the mixed commutant** (Eisert's notes, (5.9)). Let `Q` be annihilated by every pair operator
on the right and `Q'` on the left (for the projector onto the common kernel of the `Ω_{ij}`, `Q = Q'`). Every `X`
in the commutant of `U^{⊗p} ⊗ Ū^{⊗p'}` has a `Y` in the independent commutant with `Q X = Q Y` and `X Q' = Y Q'`;
in particular `Q X Q = Q Y Q`. -/
theorem exists_compress_eq {Q Q' : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hQ : ∀ i j, Q * pairOp d i j = 0) (hQ' : ∀ i j, pairOp d i j * Q' = 0)
    {X : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ} (hX : InRepCommutant (mixedRep d p p') X) :
    ∃ Y ∈ indepSpan d p p', Q * X = Q * Y ∧ X * Q' = Y * Q' := by
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := exists_add_of_inRepCommutant_mixedRep hX
  refine ⟨Y, hY, ?_, ?_⟩
  · rw [Matrix.mul_add, mul_eq_zero_of_mem_span_crossing hQ hZ, add_zero]
  · rw [Matrix.add_mul, eq_zero_mul_of_mem_span_crossing hQ' hZ, add_zero]

/-- The independent commutant lies in the mixed commutant. -/
theorem inRepCommutant_of_mem_indepSpan {Y : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hY : Y ∈ indepSpan d p p') : InRepCommutant (mixedRep d p p') Y := by
  rw [inRepCommutant_mixedRep_iff_mem_span]
  refine Submodule.span_le.2 ?_ hY
  rintro _ ⟨⟨σ₁, σ₂⟩, rfl⟩
  have := mixedPermOp_sumCongr (d := d) σ₁ σ₂⁻¹
  rw [inv_inv] at this
  exact Submodule.subset_span ⟨_, this⟩

/-! ## Kronecker permutation operators permute the walled Brauer operators -/

theorem kron_permOp_mul_apply (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p'))
    (M : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) (a : Idx d p) (b : Idx d p')
    (y : Idx d p × Idx d p') :
    ((permOp d σ₁ ⊗ₖ permOp d σ₂) * M) (a, b) y = M (a ∘ σ₁, b ∘ σ₂) y := by
  rw [mul_apply, Finset.sum_eq_single (a ∘ σ₁, b ∘ σ₂)]
  · simp [permOp_apply]
  · rintro ⟨c, e⟩ _ hce
    simp only [kroneckerMap_apply, permOp_apply]
    by_cases h1 : c = a ∘ σ₁
    · have h2 : ¬ e = b ∘ σ₂ := fun h2 => hce (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

theorem mul_kron_permOp_apply (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p'))
    (M : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ) (x : Idx d p × Idx d p') (a' : Idx d p)
    (b' : Idx d p') :
    (M * (permOp d σ₁ ⊗ₖ permOp d σ₂)) x (a', b') = M x (a' ∘ ⇑σ₁⁻¹, b' ∘ ⇑σ₂⁻¹) := by
  rw [mul_apply, Finset.sum_eq_single (a' ∘ ⇑σ₁⁻¹, b' ∘ ⇑σ₂⁻¹)]
  · have h1 : a' = (a' ∘ ⇑σ₁⁻¹) ∘ σ₁ := by funext m; simp [Equiv.Perm.inv_def]
    have h2 : b' = (b' ∘ ⇑σ₂⁻¹) ∘ σ₂ := by funext m; simp [Equiv.Perm.inv_def]
    simp only [kroneckerMap_apply, permOp_apply]
    rw [ite_eq_left h1, ite_eq_left h2, mul_one, mul_one]
  · rintro ⟨c, e⟩ _ hce
    simp only [kroneckerMap_apply, permOp_apply]
    by_cases h1 : a' = c ∘ σ₁
    · have h2 : ¬ b' = e ∘ σ₂ := fun h2 => hce (by
        rw [h1, h2]
        ext m <;> simp [Equiv.Perm.inv_def])
      rw [ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul, mul_zero]
  · simp

/-- Conjugating a walled Brauer operator by `P_{σ₁} ⊗ P_{σ₂}` conjugates its permutation by `σ₁ ⊕ σ₂`. -/
theorem kron_permOp_mul_mixedPermOp (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p'))
    (τ : Equiv.Perm (Fin p ⊕ Fin p')) :
    (permOp d σ₁ ⊗ₖ permOp d σ₂) * mixedPermOp d τ
      = mixedPermOp d (Equiv.sumCongr σ₁ σ₂ * τ * (Equiv.sumCongr σ₁ σ₂)⁻¹) * (permOp d σ₁ ⊗ₖ permOp d σ₂) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [kron_permOp_mul_apply, mul_kron_permOp_apply, mixedPermOp_apply, mixedPermOp_apply]
  refine if_congr ?_ rfl rfl
  set ρ := Equiv.sumCongr σ₁ σ₂
  have hL : Sum.elim (a' ∘ ⇑σ₁⁻¹) b ∘ ρ = Sum.elim a' (b ∘ σ₂) := by
    funext t; cases t <;> simp [ρ, Equiv.Perm.inv_def]
  have hR : Sum.elim a (b' ∘ ⇑σ₂⁻¹) ∘ ρ = Sum.elim (a ∘ σ₁) b' := by
    funext t; cases t <;> simp [ρ, Equiv.Perm.inv_def]
  have hC : (Sum.elim a (b' ∘ ⇑σ₂⁻¹) ∘ ⇑(ρ * τ * ρ⁻¹)) ∘ ρ = (Sum.elim a (b' ∘ ⇑σ₂⁻¹) ∘ ρ) ∘ τ := by
    funext t; simp
  refine Iff.trans ?_ (ρ.surjective.injective_comp_right.eq_iff (a := Sum.elim (a' ∘ ⇑σ₁⁻¹) b)
    (b := Sum.elim a (b' ∘ ⇑σ₂⁻¹) ∘ ⇑(ρ * τ * ρ⁻¹)))
  show _ ↔ Sum.elim (a' ∘ ⇑σ₁⁻¹) b ∘ ρ = (Sum.elim a (b' ∘ ⇑σ₂⁻¹) ∘ ⇑(ρ * τ * ρ⁻¹)) ∘ ρ
  rw [hL, hC, hR]

theorem kron_permOp_mul_pairOp (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) (i : Fin p) (j : Fin p') :
    (permOp d σ₁ ⊗ₖ permOp d σ₂) * pairOp d i j = pairOp d (σ₁ i) (σ₂ j) * (permOp d σ₁ ⊗ₖ permOp d σ₂) := by
  rw [pairOp, kron_permOp_mul_mixedPermOp, ← Equiv.swap_apply_apply, pairOp]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-! ## The projector onto the common kernel of the pair operators -/

/-- The sum `Σ_{i,j} pairOp d i j = d Σ_{i,j} Ω_{ij}` of all pair operators. -/
def pairSum (d p p' : ℕ) : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ := ∑ i, ∑ j, pairOp d i j

theorem isHermitian_pairSum : (pairSum d p p').IsHermitian := by
  unfold IsHermitian pairSum
  simp only [conjTranspose_sum, conjTranspose_pairOp]

theorem pairSum_inRepCommutant : InRepCommutant (mixedRep d p p') (pairSum d p p') := by
  rw [inRepCommutant_mixedRep_iff_mem_span]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, rfl⟩

/-- `P_{σ₁} ⊗ P_{σ₂}` commutes with the sum of the pair operators. -/
theorem kron_permOp_mul_pairSum (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin p')) :
    (permOp d σ₁ ⊗ₖ permOp d σ₂) * pairSum d p p' = pairSum d p p' * (permOp d σ₁ ⊗ₖ permOp d σ₂) := by
  simp only [pairSum, Finset.mul_sum, Finset.sum_mul, kron_permOp_mul_pairOp]
  refine (Finset.sum_congr rfl fun i _ =>
    Equiv.sum_comp σ₂ (fun j => pairOp d (σ₁ i) j * (permOp d σ₁ ⊗ₖ permOp d σ₂))).trans ?_
  exact Equiv.sum_comp σ₁ (fun i => ∑ j, pairOp d i j * (permOp d σ₁ ⊗ₖ permOp d σ₂))

/-- The indicator of `0`. -/
def zeroIndicator (x : ℝ) : ℝ := if x = 0 then 1 else 0

open scoped Matrix.Norms.L2Operator MatrixOrder in
/-- The projector `Q = 1 - P` onto the common kernel of the pair operators `Ω_{ij}` (Eisert's notes, (5.2)),
defined by functional calculus as the spectral projector of `pairSum d p p'` at `0`. -/
def pairKerProj (d p p' : ℕ) : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ :=
  cfc zeroIndicator (pairSum d p p')

section Proj

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem isHermitian_pairKerProj : (pairKerProj d p p').IsHermitian :=
  cfc_predicate zeroIndicator (pairSum d p p')

theorem continuousOn_spectrum_pairSum (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (pairSum d p p')) :=
  (Matrix.finite_real_spectrum (A := pairSum d p p')).continuousOn f

/-- `Q² = Q`. -/
theorem pairKerProj_mul_self : pairKerProj d p p' * pairKerProj d p p' = pairKerProj d p p' := by
  rw [pairKerProj, ← cfc_mul zeroIndicator zeroIndicator _ (continuousOn_spectrum_pairSum _)
    (continuousOn_spectrum_pairSum _)]
  congr 1
  funext x
  unfold zeroIndicator
  split_ifs <;> simp

/-- `Q · Σ_{ij} pairOp d i j = 0`. -/
theorem pairKerProj_mul_pairSum : pairKerProj d p p' * pairSum d p p' = 0 := by
  have hS : IsSelfAdjoint (pairSum d p p') := isHermitian_pairSum
  have h0 : (fun x : ℝ => zeroIndicator x * x) = fun _ => 0 := by
    funext x; unfold zeroIndicator; split_ifs with h <;> simp [h]
  calc pairKerProj d p p' * pairSum d p p'
        = cfc zeroIndicator (pairSum d p p') * cfc (fun x : ℝ => x) (pairSum d p p') := by
          rw [cfc_id' ℝ (pairSum d p p') hS]; rfl
    _ = 0 := by
          rw [← cfc_mul _ _ _ (continuousOn_spectrum_pairSum _) (continuousOn_spectrum_pairSum _), h0,
            cfc_const_zero]

/-- `Q` commutes with everything that commutes with `Σ_{ij} pairOp d i j`. -/
theorem commute_pairKerProj {B : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (h : Commute (pairSum d p p') B) : Commute (pairKerProj d p p') B :=
  h.cfc_real zeroIndicator

/-- `Q` lies in the mixed commutant. -/
theorem pairKerProj_inRepCommutant : InRepCommutant (mixedRep d p p') (pairKerProj d p p') := fun g =>
  (commute_pairKerProj (pairSum_inRepCommutant g).symm).eq.symm

/-- Every pair operator annihilates `Q`: `pairOp d i j * Q = 0`. -/
theorem pairOp_mul_pairKerProj (i : Fin p) (j : Fin p') : pairOp d i j * pairKerProj d p p' = 0 := by
  set Q := pairKerProj d p p'
  have hQ : Qᴴ = Q := isHermitian_pairKerProj
  have key : ∀ i j, (pairOp d i j * Q)ᴴ * (pairOp d i j * Q) = (d : ℂ) • (Q * pairOp d i j * Q) := by
    intro i j
    rw [conjTranspose_mul, hQ, conjTranspose_pairOp, Matrix.mul_assoc, ← Matrix.mul_assoc (pairOp d i j),
      pairOp_mul_pairOp, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
  have hsum : ∑ i, ∑ j, (pairOp d i j * Q)ᴴ * (pairOp d i j * Q) = 0 := by
    simp_rw [key]
    rw [show (∑ i, ∑ j, (d : ℂ) • (Q * pairOp d i j * Q)) = (d : ℂ) • (Q * pairSum d p p' * Q) by
      simp only [pairSum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]]
    rw [pairKerProj_mul_pairSum, Matrix.zero_mul, smul_zero]
  have hnn : ∀ i j, 0 ≤ (pairOp d i j * Q)ᴴ * (pairOp d i j * Q) := fun i j =>
    Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j).1 hsum i
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 h1 j (Finset.mem_univ _)
  exact Matrix.conjTranspose_mul_self_eq_zero.1 h2

/-- `Q * pairOp d i j = 0`. -/
theorem pairKerProj_mul_pairOp (i : Fin p) (j : Fin p') : pairKerProj d p p' * pairOp d i j = 0 := by
  have h := congrArg conjTranspose (pairOp_mul_pairKerProj (d := d) i j)
  rwa [conjTranspose_mul, isHermitian_pairKerProj, conjTranspose_pairOp, conjTranspose_zero] at h

/-- `Q` commutes with the independent commutant. -/
theorem commute_pairKerProj_of_mem_indepSpan {Y : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hY : Y ∈ indepSpan d p p') : Commute (pairKerProj d p p') Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨σ₁, σ₂⟩, rfl⟩ := hx
    exact commute_pairKerProj (kron_permOp_mul_pairSum σ₁ σ₂).symm
  | zero => exact Commute.zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx => exact hx.smul_right c

/-- **`Q` is central in the mixed commutant** (Eisert's notes, (5.9), first half): `Q` lies in the commutant of
`U^{⊗p} ⊗ Ū^{⊗p'}` (`pairKerProj_inRepCommutant`) and commutes with every element of it. -/
theorem commute_pairKerProj_of_inRepCommutant {X : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hX : InRepCommutant (mixedRep d p p') X) : Commute (pairKerProj d p p') X := by
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := exists_add_of_inRepCommutant_mixedRep hX
  have h1 : pairKerProj d p p' * Z = 0 :=
    mul_eq_zero_of_mem_span_crossing (fun i j => pairKerProj_mul_pairOp i j) hZ
  have h2 : Z * pairKerProj d p p' = 0 :=
    eq_zero_mul_of_mem_span_crossing (fun i j => pairOp_mul_pairKerProj i j) hZ
  show _ * (Y + Z) = (Y + Z) * _
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2, (commute_pairKerProj_of_mem_indepSpan hY).eq]

/-- **Compression to the common kernel** (Eisert's notes, (5.9), second half): `Q A Q = Q B Q`, where `A` is the
commutant of `U^{⊗p} ⊗ Ū^{⊗p'}` and `B ⊆ A` the independent commutant (`indepSpan`,
`inRepCommutant_of_mem_indepSpan`). -/
theorem exists_pairKerProj_compress {X : Matrix (Idx d p × Idx d p') (Idx d p × Idx d p') ℂ}
    (hX : InRepCommutant (mixedRep d p p') X) :
    ∃ Y ∈ indepSpan d p p', pairKerProj d p p' * X * pairKerProj d p p'
      = pairKerProj d p p' * Y * pairKerProj d p p' := by
  obtain ⟨Y, hY, h1, -⟩ := exists_compress_eq (fun i j => pairKerProj_mul_pairOp (d := d) i j)
    (fun i j => pairOp_mul_pairKerProj (d := d) i j) hX
  exact ⟨Y, hY, by rw [h1]⟩

end Proj

end Mixed

/-! ## The complement of the common kernel -/

section Kernel

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- `1 − Q = S⁻¹ S` with `S = pairSum d p p'` and `S⁻¹ = cfc (·)⁻¹ S` its inverse on the support. -/
theorem one_sub_pairKerProj_eq_mul (d p p' : ℕ) :
    1 - pairKerProj d p p' = cfc (fun x : ℝ => x⁻¹) (pairSum d p p') * pairSum d p p' := by
  have hS : IsSelfAdjoint (pairSum d p p') := isHermitian_pairSum
  calc 1 - pairKerProj d p p' = cfc (fun x : ℝ => 1 - zeroIndicator x) (pairSum d p p') := by
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) zeroIndicator (pairSum d p p') (continuousOn_spectrum_pairSum _)
          (continuousOn_spectrum_pairSum _), cfc_const_one ℝ (pairSum d p p') hS]
        rfl
    _ = cfc (fun x : ℝ => x⁻¹ * x) (pairSum d p p') := cfc_congr fun x _ => by
        unfold zeroIndicator
        split_ifs with h
        · simp [h]
        · simp [h]
    _ = cfc (fun x : ℝ => x⁻¹) (pairSum d p p') * pairSum d p p' := by
        rw [cfc_mul _ _ (pairSum d p p') (continuousOn_spectrum_pairSum _) (continuousOn_spectrum_pairSum _),
          cfc_id' ℝ (pairSum d p p') hS]

end Kernel

/-! ## The walled Brauer condition of a transposition -/

/-- `Sum.elim a' b = Sum.elim a b' ∘ (inl i inr j)` iff `a i = b j`, `a' i = b' j`, and `a, a'` agree off `i`, `b, b'`
agree off `j`. -/
theorem sumElim_eq_comp_swap_iff {γ : Type*} {p p' : ℕ} (i : Fin (p + 1)) (j : Fin (p' + 1))
    (a a' : Fin (p + 1) → γ) (b b' : Fin (p' + 1) → γ) :
    Sum.elim a' b = Sum.elim a b' ∘ Equiv.swap (Sum.inl i) (Sum.inr j) ↔
      a i = b j ∧ a' i = b' j ∧ Fin.removeNth i a' = Fin.removeNth i a ∧ Fin.removeNth j b' = Fin.removeNth j b := by
  constructor
  · intro h
    have hi := congrFun h (Sum.inl i)
    have hj := congrFun h (Sum.inr j)
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Sum.elim_inl,
      Sum.elim_inr] at hi hj
    refine ⟨hj.symm, hi, funext fun k => ?_, funext fun k => ?_⟩
    · have hk := congrFun h (Sum.inl (i.succAbove k))
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne (Fin.succAbove_ne i k))
        Sum.inl_ne_inr] at hk
      simpa [Fin.removeNth_apply] using hk
    · have hk := congrFun h (Sum.inr (j.succAbove k))
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
        (Sum.inr_injective.ne (Fin.succAbove_ne j k))] at hk
      simpa [Fin.removeNth_apply] using hk.symm
  · rintro ⟨h1, h2, h3, h4⟩
    funext s
    rcases s with m | m
    · rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨k, rfl⟩
      · simpa using h2
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne (Fin.succAbove_ne i k))
          Sum.inl_ne_inr]
        simpa [Fin.removeNth_apply] using congrFun h3 k
    · rcases Fin.eq_self_or_eq_succAbove j m with rfl | ⟨k, rfl⟩
      · simpa using h1.symm
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
          (Sum.inr_injective.ne (Fin.succAbove_ne j k))]
        simpa [Fin.removeNth_apply] using (congrFun h4 k).symm

/-- The walled Brauer condition is invariant under an injective relabelling of the alphabet. -/
theorem sumElim_comp_injective_iff {γ δ : Type*} {p p' : ℕ} {f : γ → δ} (hf : Function.Injective f)
    (σ : Equiv.Perm (Fin p ⊕ Fin p')) (a a' : Fin p → γ) (b b' : Fin p' → γ) :
    Sum.elim (fun k => f (a' k)) (fun k => f (b k)) = Sum.elim (fun k => f (a k)) (fun k => f (b' k)) ∘ σ ↔
      Sum.elim a' b = Sum.elim a b' ∘ σ := by
  have e1 : Sum.elim (fun k => f (a' k)) (fun k => f (b k)) = f ∘ Sum.elim a' b := by
    funext s; rcases s with s | s <;> rfl
  have e2 : Sum.elim (fun k => f (a k)) (fun k => f (b' k)) = f ∘ Sum.elim a b' := by
    funext s; rcases s with s | s <;> rfl
  rw [e1, e2, Function.comp_assoc]
  exact hf.comp_left.eq_iff

end Rqc.Weingarten
