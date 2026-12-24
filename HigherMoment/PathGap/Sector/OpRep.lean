import PathGap.Sector.Cross
import PathGap.Sector.Variance
import RqcLean.Haar.Weingarten.Casimir

/-!
# The infinitesimal conjugation action on operators on `t` copies

The matrices `X` on `ℂ^ι` act on the operators `M` on `t` copies of `ℂ^ι` by the commutator with
`lieActι t X = ∑_c 1 ⊗ ⋯ ⊗ X ⊗ ⋯ ⊗ 1`. With the Hilbert–Schmidt inner product this is a `LieRep`.

* `opRep t ι`: the representation; `opRep_casimir`: its Casimir operator is `Rqc.Weingarten.casimir`;
* `isFixedEigenvector_opRep`: a normalised eigenvector `M` of the Casimir operator that commutes with `(b ⊗ 1)^{⊗t}` and
  `(1 ⊗ u)^{⊗t}` for all unitaries `b`, `u` is a fixed eigenvector for the splitting `α | β`.
-/

open Matrix Kronecker Rqc Rqc.Weingarten

noncomputable section

namespace PathGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The action `M ↦ [lieActι t X, M]` on operators on `t` copies of `ℂ^ι`, as a representation on
`EuclideanSpace ℂ _`. -/
def opRep (t : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LieRep ι (EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) where
  ρ := LinearMap.mk₂ ℂ (fun X w => vecE (lieActι t X * vecE.symm w - vecE.symm w * lieActι t X))
    (fun X Y w => by rw [← map_add, lieActι_add, Matrix.add_mul, Matrix.mul_add]; congr 1; abel)
    (fun c X w => by rw [← map_smul, lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (fun X w w' => by rw [← map_add, map_add, Matrix.add_mul, Matrix.mul_add]; congr 1; abel)
    (fun c X w => by rw [← map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  lie X Y w := by
    simp only [LinearMap.mk₂_apply, LinearEquiv.symm_apply_apply, lieActι_commutator, ← map_sub]
    congr 1
    noncomm_ring
  adj X w w' := by
    obtain ⟨M, rfl⟩ := vecE.surjective w
    obtain ⟨N, rfl⟩ := vecE.surjective w'
    simp only [LinearMap.mk₂_apply, LinearEquiv.symm_apply_apply, inner_vecE, ← conjTranspose_lieActι,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (lieActι t X)ᴴ, Matrix.mul_assoc]
  one := by
    ext1 w
    simp [LinearMap.mk₂_apply, lieActι_one]

theorem opRep_vecE (X : Matrix ι ι ℂ) (M : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (opRep t ι).ρ X (vecE M) = vecE (lieActι t X * M - M * lieActι t X) := rfl

theorem opRep_casimir (M : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    (opRep t ι).casimir (vecE M) = vecE (Rqc.Weingarten.casimir M) := by
  simp only [LieRep.casimir, LinearMap.sum_apply, LinearMap.comp_apply, opRep_vecE, Rqc.Weingarten.casimir,
    genAct_eq_commutator, map_sum]

/-- Conjugation by `V^{⊗t}` for a unitary `V`, as a linear isometry. -/
def conjIso (t : ℕ) {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →ₗᵢ[ℂ] EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) :=
  LinearMap.isometryOfInner
    { toFun := fun w => vecE (tpowι t V * vecE.symm w * (tpowι t V)ᴴ)
      map_add' := fun w w' => by rw [← map_add, map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c w => by rw [RingHom.id_apply, ← map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul] }
    (fun w w' => by
      obtain ⟨M, rfl⟩ := vecE.surjective w
      obtain ⟨N, rfl⟩ := vecE.surjective w'
      have h : (tpowι t V)ᴴ * tpowι t V = 1 :=
        conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t ⟨V, hV⟩)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, inner_vecE, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      calc (tpowι t V * (Mᴴ * (tpowι t V)ᴴ) * (tpowι t V * N * (tpowι t V)ᴴ)).trace
          = (tpowι t V * (Mᴴ * ((tpowι t V)ᴴ * tpowι t V) * N * (tpowι t V)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Mᴴ * N).trace := by
            rw [h, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one])

theorem conjIso_vecE {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix (Fin t → ι) (Fin t → ι) ℂ) :
    conjIso t hV (vecE M) = vecE (tpowι t V * M * (tpowι t V)ᴴ) := rfl

/-- Conjugation by `V^{⊗t}` moves the action of `X` to that of `V X Vᴴ`. -/
theorem conjIso_opRep {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ)
    (w : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :
    conjIso t hV ((opRep t ι).ρ X w) = (opRep t ι).ρ (V * X * Vᴴ) (conjIso t hV w) := by
  obtain ⟨M, rfl⟩ := vecE.surjective w
  have h : (tpowι t V)ᴴ * tpowι t V = 1 :=
    conjTranspose_mul_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t ⟨V, hV⟩)
  have h1 : ∀ A : Matrix (Fin t → ι) (Fin t → ι) ℂ, (tpowι t V)ᴴ * (tpowι t V * A) = A := fun A => by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [opRep_vecE, conjIso_vecE, conjIso_vecE, opRep_vecE, ← conj_lieActι t hV]
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1]

section Split

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `B ↦ B ⊗ 1` in the coordinates `e`. -/
def embLeft (e : α × β ≃ ι) : Matrix α α ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun B => (B ⊗ₖ (1 : Matrix β β ℂ)).submatrix e.symm e.symm
      map_add' := fun B C => by rw [Matrix.add_kronecker]; rfl
      map_smul' := fun c B => by rw [Matrix.smul_kronecker]; rfl }
    (by simp) (fun B C => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one])

/-- `Y ↦ 1 ⊗ Y` in the coordinates `e`. -/
def embRight (e : α × β ≃ ι) : Matrix β β ℂ →ₐ[ℂ] Matrix ι ι ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun B => ((1 : Matrix α α ℂ) ⊗ₖ B).submatrix e.symm e.symm
      map_add' := fun B C => by rw [Matrix.kronecker_add]; rfl
      map_smul' := fun c B => by rw [Matrix.kronecker_smul]; rfl }
    (by simp) (fun B C => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one])

theorem embLeft_apply (e : α × β ≃ ι) (B : Matrix α α ℂ) :
    embLeft e B = (B ⊗ₖ (1 : Matrix β β ℂ)).submatrix e.symm e.symm := rfl

theorem embRight_apply (e : α × β ≃ ι) (Y : Matrix β β ℂ) :
    embRight e Y = ((1 : Matrix α α ℂ) ⊗ₖ Y).submatrix e.symm e.symm := rfl

theorem embLeft_mul_embRight (e : α × β ≃ ι) (B : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    embLeft e B * embRight e Y = embRight e Y * embLeft e B := by
  rw [embLeft_apply, embRight_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem embRight_mem_unitaryGroup (e : α × β ≃ ι) {u : Matrix β β ℂ} (hu : u ∈ Matrix.unitaryGroup β ℂ) :
    embRight e u ∈ Matrix.unitaryGroup ι ℂ := by
  have h : (embRight e u)ᴴ = embRight e uᴴ := by
    rw [embRight_apply, embRight_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  rw [mem_unitaryGroup_iff_conjTranspose_mul, h, ← map_mul, conjTranspose_mul_self_of_mem_unitaryGroup hu, map_one]

/-- Hypotheses: `M` has norm one (`hn`), is an eigenvector of the Casimir operator with eigenvalue `L` (`hL`), and
commutes with `(b ⊗ 1)^{⊗t}` (`hA`) and `(1 ⊗ u)^{⊗t}` (`hB`) for all unitaries `b` on `ℂ^α` and `u` on `ℂ^β`. -/
theorem isFixedEigenvector_opRep (e : α × β ≃ ι) {M : Matrix (Fin t → ι) (Fin t → ι) ℂ} {L : ℝ} (hn : ‖vecE M‖ = 1)
    (hL : Rqc.Weingarten.casimir M = (L : ℂ) • M)
    (hA : ∀ b : UGι α, tpowι t (embLeft e (b : Matrix α α ℂ)) * M = M * tpowι t (embLeft e (b : Matrix α α ℂ)))
    (hB : ∀ u : UGι β, tpowι t (embRight e (u : Matrix β β ℂ)) * M = M * tpowι t (embRight e (u : Matrix β β ℂ))) :
    ((opRep t ι).reindex e).IsFixedEigenvector (vecE M) L where
  norm_eq := hn
  left B := by
    rw [LieRep.reindex_apply, opRep_vecE, ← embLeft_apply, lieActι_comm_of_unitary (embLeft e) hA B, sub_self, map_zero]
  right Y := by
    rw [LieRep.reindex_apply, opRep_vecE, ← embRight_apply, lieActι_comm_of_unitary (embRight e) hB Y, sub_self,
      map_zero]
  casimir := by rw [LieRep.reindex_casimir, opRep_casimir, hL, map_smul]
  invariant u hu := by
    have hV := embRight_mem_unitaryGroup e hu
    refine ⟨conjIso t hV, ?_, fun X w => ?_⟩
    · rw [conjIso_vecE, hB ⟨u, hu⟩, Matrix.mul_assoc,
        mul_conjTranspose_self_of_mem_unitaryGroup (tpowι_mem_unitaryGroup t ⟨_, hV⟩), Matrix.mul_one]
    · have h : (((1 : Matrix α α ℂ) ⊗ₖ u) * X * ((1 : Matrix α α ℂ) ⊗ₖ u)ᴴ).submatrix e.symm e.symm =
          embRight e u * X.submatrix e.symm e.symm * (embRight e u)ᴴ := by
        rw [embRight_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      rw [LieRep.reindex_apply, LieRep.reindex_apply, h, conjIso_opRep]

end Split

end PathGap

end
