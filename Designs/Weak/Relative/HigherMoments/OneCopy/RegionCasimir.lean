import Designs.Weak.Relative.HigherMoments.Brickwork.ContractCopy
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates
import RqcLean.Haar.Weingarten.DegreeEigenvalue
import RqcLean.Haar.Weingarten.LieActionCopies
import RqcLean.Haar.Weingarten.SiteCasimir
import RqcLean.Haar.Weingarten.SiteRegions
import RqcLean.Matrix.Projections.SpectralStep

/-!
# The Casimir operator of a region, on copies with a reference

The unitaries of the register act on operators on `t` copies and a reference by conjugation with `U^{⊗t} ⊗ 1`. For a
set `S` of sites, `regionV q t α S` is the Casimir operator of this action for the unitaries on `S`, divided by the
dimension `q^|S|`. It is a nonnegative operator on the Hilbert space of operators; it vanishes on the range of the
average over `S`, it is at least the degree on `S`, and at most twice the square of the degree. In contrast to the
projections to low degree it can be compared before and after a gate that leaves `S`.

`copiesAction` (`RqcLean/Haar/Weingarten/LieActionCopies.lean`) is the same action without a reference.

## Main definitions and results

* `refAction n q t α`: the action as a `LieAction`; `regionV q t α S`; `regionVLow q t α S τ`: the spectral projection
  to `regionV ≤ τ`.
* `commute_regionV`, `commute_regionV_regionCE`, `commute_regionVLow_regionCE`: nested or disjoint regions commute.
* `commute_regionV_regionLow`, `commute_regionVLow_regionLow`: the same for the projections to low degree.
* `regionVLow_zero`: the range of the average over `S` is the kernel of `regionV S`.
* `regionLow_mul_regionVLow`, `regionVLow_mul_regionLow`: comparison with the degree in both directions.
* `regionV_le_of_subset`: monotone in the region, up to a power of the dimension that is added.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM vecE splitReg)

variable {n : ℕ} (q t : ℕ) (α : Type) [Fintype α] [DecidableEq α]

/-- The space of operators on `t` copies and a reference, with the Hilbert–Schmidt inner product. -/
abbrev OpSpace (n q t : ℕ) (α : Type) [Fintype α] : Type :=
  EuclideanSpace ℂ ((PReg n q t 0 × α) × (PReg n q t 0 × α))

/-- The infinitesimal action of `M` on `t` copies, tensored with the identity on the reference. -/
def copyLie (M : Matrix (Reg n q) (Reg n q) ℂ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  ((lieActι t M).submatrix Prod.fst Prod.fst : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) ⊗ₖ (1 : Matrix α α ℂ)

/-- `X ↦ [M, X]`, where `M` acts infinitesimally on the `t` copies. -/
def copyComm (M : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  LinearMap.mulLeft ℂ (copyLie q t α M) - LinearMap.mulRight ℂ (copyLie q t α M)

/-! ## Matrices on the copies, and blocks for fixed values of the reference -/

section Blocks

variable {q t α}

/-- A matrix on the copies, tensored with the identity on the reference. -/
def refLift (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  (A.submatrix Prod.fst Prod.fst : Matrix (PReg n q t 0) (PReg n q t 0) ℂ) ⊗ₖ (1 : Matrix α α ℂ)

omit [Fintype α] in
theorem refLift_apply (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) (J K : Fin t → Reg n q)
    (u v : Fin 0 → Reg n q) (a b : α) :
    refLift A ((J, u), a) ((K, v), b) = A J K * (1 : Matrix α α ℂ) a b := rfl

omit [Fintype α] in
theorem copyLie_eq_refLift (M : Matrix (Reg n q) (Reg n q) ℂ) : copyLie q t α M = refLift (lieActι t M) := rfl

theorem coe_parRepA_eq_refLift (g : UG (Reg n q)) :
    (parRepA t 0 α g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) =
      refLift (Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ)) := by
  ext x y
  exact parRepA_zero_apply t g x y

omit [Fintype α] in
theorem conjTranspose_refLift (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) :
    (refLift A : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)ᴴ = refLift Aᴴ := by
  rw [refLift, refLift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]

omit [Fintype α] [DecidableEq α] in
/-- A matrix is determined by its blocks for fixed values of the reference. -/
theorem eq_of_copiesBlock {X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (h : ∀ a b, copiesBlock t a b X = copiesBlock t a b Y) : X = Y := by
  ext ⟨⟨J, u⟩, a⟩ ⟨⟨K, v⟩, b⟩
  obtain rfl : u = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : v = Fin.elim0 := Subsingleton.elim _ _
  exact congrFun (congrFun (h a b) J) K

theorem copiesBlock_refLift_mul (a b : α) (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (refLift A * X) = A * copiesBlock t a b X := by
  ext J K
  rw [copiesBlock_apply, Matrix.mul_apply, sum_preg_ref, Finset.sum_eq_single a]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [refLift_apply, Matrix.one_apply_eq, mul_one, copiesBlock_apply]
  · intro a' _ ha
    refine Finset.sum_eq_zero fun J' _ => ?_
    rw [refLift_apply, Matrix.one_apply_ne ha.symm, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem copiesBlock_mul_refLift (a b : α) (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (X * refLift A) = copiesBlock t a b X * A := by
  ext J K
  rw [copiesBlock_apply, Matrix.mul_apply, sum_preg_ref, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [refLift_apply, Matrix.one_apply_eq, mul_one, copiesBlock_apply]
  · intro b' _ hb
    refine Finset.sum_eq_zero fun J' _ => ?_
    rw [refLift_apply, Matrix.one_apply_ne hb, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The blocks of `[M, X]`. -/
theorem copiesBlock_copyComm (a b : α) (M : Matrix (Reg n q) (Reg n q) ℂ)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (copyComm q t α M X) = lieCommL t M (copiesBlock t a b X) := by
  show copiesBlock t a b (copyLie q t α M * X - X * copyLie q t α M) = _
  rw [map_sub, copyLie_eq_refLift, copiesBlock_refLift_mul, copiesBlock_mul_refLift, lieCommL_apply]

/-- The blocks of `(g^{⊗t} ⊗ 1) X (g^{⊗t} ⊗ 1)ᴴ`. -/
theorem copiesBlock_mulConjL (a b : α) (g : UG (Reg n q)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (mulConjL (parRepA t 0 α g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) X) =
      Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ) * copiesBlock t a b X *
        (Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ))ᴴ := by
  rw [mulConjL_apply, coe_parRepA_eq_refLift, conjTranspose_refLift, copiesBlock_mul_refLift, copiesBlock_refLift_mul]

theorem copiesBlock_mulConjL_conjTranspose (a b : α) (g : UG (Reg n q))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (mulConjL (parRepA t 0 α g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)ᴴ X) =
      (Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ))ᴴ * copiesBlock t a b X *
        Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [mulConjL_apply, Matrix.conjTranspose_conjTranspose, coe_parRepA_eq_refLift, conjTranspose_refLift,
    copiesBlock_mul_refLift, copiesBlock_refLift_mul]

/-- For the Hilbert–Schmidt inner product the adjoint of `copyComm M` is `copyComm Mᴴ`. -/
theorem trace_copyComm (M : Matrix (Reg n q) (Reg n q) ℂ) (X Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    ((copyComm q t α M X)ᴴ * Y).trace = (Xᴴ * copyComm q t α Mᴴ Y).trace := by
  have h : (copyLie q t α M)ᴴ = copyLie q t α Mᴴ := by
    rw [copyLie_eq_refLift, copyLie_eq_refLift, conjTranspose_refLift, conjTranspose_lieActι]
  show ((copyLie q t α M * X - X * copyLie q t α M)ᴴ * Y).trace =
    (Xᴴ * (copyLie q t α Mᴴ * Y - Y * copyLie q t α Mᴴ)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, h, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

end Blocks

variable (n) in
/-- The infinitesimal action of the matrices, as a linear map; the field `rho` of `refAction`. -/
def refRho : Matrix (Reg n q) (Reg n q) ℂ →ₗ[ℂ] (OpSpace n q t α →L[ℂ] OpSpace n q t α) where
  toFun M := hsCLM (copyComm q t α M)
  map_add' M N := Rqc.clm_ext_vecE fun X => by
    rw [_root_.add_apply, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, ← map_add]
    refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
    rw [map_add]
    simp only [copiesBlock_copyComm, lieCommL_apply, lieActι_add, add_mul, mul_add]
    abel
  map_smul' c M := Rqc.clm_ext_vecE fun X => by
    rw [_root_.smul_apply, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, ← map_smul]
    refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
    rw [map_smul]
    simp only [copiesBlock_copyComm, lieCommL_apply, lieActι_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      RingHom.id_apply]

/-- Conjugation with a unitary matrix, as a unitary operator on the Hilbert space of matrices. -/
def conjUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] : Matrix.unitaryGroup ι ℂ →*
    unitary (EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι)) where
  toFun V := ⟨hsCLM (mulConjL (V : Matrix ι ι ℂ)), hsCLM_mulConjL_mem_unitary V.2⟩
  map_one' := Subtype.ext hsCLM_mulConjL_one
  map_mul' _ _ := Subtype.ext (hsCLM_mulConjL_mul _ _)

variable (n) in
/-- The action of the unitaries by conjugation; the field `R` of `refAction`. -/
def refR : UG (Reg n q) →* unitary (OpSpace n q t α →L[ℂ] OpSpace n q t α) :=
  conjUnitary.comp (parRepA t 0 α).toMonoidHom

section Fields

variable {q t α}

theorem refRho_vecE (M : Matrix (Reg n q) (Reg n q) ℂ) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    refRho n q t α M (vecE X) = vecE (copyComm q t α M X) := Rqc.hsCLM_vecE _ _

theorem coe_refR (g : UG (Reg n q)) : (refR n q t α g : OpSpace n q t α →L[ℂ] OpSpace n q t α) =
    hsCLM (mulConjL (parRepA t 0 α g : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)) := rfl

theorem refRho_lie (M N : Matrix (Reg n q) (Reg n q) ℂ) :
    refRho n q t α (M * N - N * M) = refRho n q t α M * refRho n q t α N - refRho n q t α N * refRho n q t α M :=
  Rqc.clm_ext_vecE fun X => by
    rw [_root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [refRho_vecE]
    rw [← map_sub]
    refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
    rw [map_sub]
    simp only [copiesBlock_copyComm, lieCommL_apply, lieActι_commutator]
    noncomm_ring

theorem refRho_one : refRho n q t α 1 = 0 := Rqc.clm_ext_vecE fun X => by
  rw [refRho_vecE, _root_.zero_apply, ← map_zero vecE]
  refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
  rw [copiesBlock_copyComm, lieCommL_apply, lieActι_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, sub_self, map_zero]

theorem refR_conj (g : UG (Reg n q)) (M : Matrix (Reg n q) (Reg n q) ℂ) :
    (refR n q t α g : OpSpace n q t α →L[ℂ] OpSpace n q t α) * refRho n q t α M *
        star (refR n q t α g : OpSpace n q t α →L[ℂ] OpSpace n q t α) =
      refRho n q t α ((g : Matrix (Reg n q) (Reg n q) ℂ) * M * (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ) :=
  Rqc.clm_ext_vecE fun X => by
    have hW : Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ) * (Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ))ᴴ = 1 :=
      Rqc.mul_conjTranspose_self_of_mem_unitaryGroup (Rqc.tpowι_mem_unitaryGroup t g)
    have hW' : ∀ Z : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ, Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ) *
        ((Rqc.tpowι t (g : Matrix (Reg n q) (Reg n q) ℂ))ᴴ * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, coe_refR, star_hsCLM_mulConjL, Rqc.hsCLM_vecE, refRho_vecE,
      Rqc.hsCLM_vecE, refRho_vecE]
    refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
    rw [copiesBlock_mulConjL, copiesBlock_copyComm, copiesBlock_mulConjL_conjTranspose, copiesBlock_copyComm,
      lieCommL_apply t ((g : Matrix (Reg n q) (Reg n q) ℂ) * M * (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ),
      ← conj_lieActι t g.2]
    simp only [lieCommL_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hW, hW', Matrix.mul_one]

theorem refRho_eq_zero_of_fixed (p : Matrix (Reg n q) (Reg n q) ℂ) (hp : pᴴ = p) (hpp : p * p = p)
    (φ : OpSpace n q t α)
    (h : ∀ (g : UG (Reg n q)) (z : ℂ), ‖z‖ = 1 → (g : Matrix (Reg n q) (Reg n q) ℂ) = 1 + (z - 1) • p →
      (refR n q t α g : OpSpace n q t α →L[ℂ] OpSpace n q t α) φ = φ) : refRho n q t α p φ = 0 := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective φ
  rw [refRho_vecE, ← map_zero vecE]
  refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
  have h1 : lieActι t p * copiesBlock t a b X = copiesBlock t a b X * lieActι t p :=
    lieActι_comm_of_forall_norm_one fun z hz => by
      obtain ⟨g, hg⟩ : ∃ g : UG (Reg n q), (g : Matrix (Reg n q) (Reg n q) ℂ) = 1 + (z - 1) • p :=
        ⟨⟨_, one_add_smul_mem_unitaryGroup hp hpp hz⟩, rfl⟩
      have h2 := h g z hz hg
      rw [coe_refR, Rqc.hsCLM_vecE] at h2
      have h3 := congrArg (copiesBlock t a b) (vecE.injective h2)
      rw [copiesBlock_mulConjL] at h3
      rw [← hg]
      exact Rqc.mul_comm_of_conj_eq (Rqc.tpowι_mem_unitaryGroup t g) h3
  rw [copiesBlock_copyComm, lieCommL_apply, h1, sub_self, map_zero]

end Fields

variable (n) in
/-- **The action on operators on `t` copies and a reference.** A matrix acts by the commutator with `copyLie`, a unitary
`U` by conjugation with `parRepA t 0 α U`. -/
def refAction : LieAction (Reg n q) (OpSpace n q t α) where
  rho := refRho n q t α
  map_lie := refRho_lie
  map_conjTranspose M := (Rqc.star_hsCLM (trace_copyComm M)).symm
  map_one := refRho_one
  R := refR n q t α
  continuous_R := continuous_hsCLM_mulConjL (continuous_subtype_val.comp (parRepA t 0 α).continuous_toFun)
  R_conj := refR_conj
  rho_eq_zero_of_fixed := refRho_eq_zero_of_fixed

/-- The Casimir operator of the unitaries on the sites in `S`, divided by the dimension of `S`. -/
def regionV (S : Finset (Fin n)) : OpSpace n q t α →L[ℂ] OpSpace n q t α := (refAction n q t α).V (splitReg S q)

/-- The spectral projection of `regionV` to the eigenvalues at most `τ`. -/
def regionVLow (S : Finset (Fin n)) (τ : ℝ) : OpSpace n q t α →L[ℂ] OpSpace n q t α :=
  Rqc.specLow (regionV q t α S) τ

variable {q t α}

omit [DecidableEq α] in
/-- The squared norm of an operator is the squared norm of the vector. -/
theorem norm_vecE_sq (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) : ‖vecE X‖ ^ 2 = hsN X :=
  Rqc.norm_sq_vecE X

/-! ## The operators in terms of the blocks -/

theorem embedRegion_eq_embFst_splitReg (S : Finset (Fin n)) (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) :
    embedRegion S u = embFst (splitReg S q) u := by
  ext x y
  rw [embFst_splitReg, Rqc.embedGate_apply']
  change (if AgreeOff S x y then u (restrictB S x) (restrictB S y) else 0) = _
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [ite_eq_left (show AgreeOff S x y from h), ite_eq_left h, mul_one]
    rfl
  · rw [ite_eq_right (show ¬ AgreeOff S x y from h), ite_eq_right h, mul_zero]

theorem regionRep_eq_embFstU (S : Finset (Fin n)) (u : UG (↥S → Fin q)) :
    regionRep S u = embFstU (splitReg S q) u := Subtype.ext (embedRegion_eq_embFst_splitReg S _)

theorem refAction_rho (M : Matrix (Reg n q) (Reg n q) ℂ) : (refAction n q t α).rho M = hsCLM (copyComm q t α M) := rfl

/-- A unitary on the sites in `S` acts by conjugation. -/
theorem refAction_R_vecE (S : Finset (Fin n)) (u : UG (↥S → Fin q))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    ((refAction n q t α).R (embFstU (splitReg S q) u) : OpSpace n q t α →L[ℂ] OpSpace n q t α) (vecE X) =
      vecE (((parRepA t 0 α).comp (regionRep S) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) * X *
        ((parRepA t 0 α).comp (regionRep S) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)ᴴ) := by
  rw [← regionRep_eq_embFstU]
  exact Rqc.hsCLM_vecE _ _

theorem regionV_vecE (S : Finset (Fin n)) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    regionV q t α S (vecE X) = vecE ((((Fintype.card (↥S → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ a : ↥S → Fin q, ∑ b : ↥S → Fin q, copyComm q t α (embFst (splitReg S q) (Matrix.single a b 1))
        (copyComm q t α (embFst (splitReg S q) (Matrix.single b a 1)) X)) := by
  rw [regionV, LieAction.V, _root_.smul_apply, map_smul]
  congr 1
  simp only [LieAction.casOn_eq_sum, _root_.sum_apply, mul_apply_eq_comp, refAction_rho, Rqc.hsCLM_vecE, map_sum]

/-- The blocks of an eigenvector of `regionV S` are eigenvectors of the Casimir operator without a reference. -/
theorem regionCas_copiesBlock (hq : 1 ≤ q) {S : Finset (Fin n)} {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    {c : ℝ} (h : regionV q t α S (vecE X) = (c : ℂ) • vecE X) (a b : α) :
    regionCas (splitReg S q) (copiesBlock t a b X) =
      ((Fintype.card (↥S → Fin q) * c : ℝ) : ℂ) • copiesBlock t a b X := by
  have := nonempty_region hq S
  refine (copiesAction_V_vecE_eq_smul_iff (splitReg S q) _ c).1 ?_
  rw [regionV_vecE, ← map_smul] at h
  have h1 := congrArg (copiesBlock t a b) (vecE.injective h)
  rw [map_smul, map_smul, map_sum] at h1
  simp only [map_sum, copiesBlock_copyComm] at h1
  rw [copiesAction_V_vecE, h1, map_smul]

/-- The blocks of the part of low degree. -/
theorem copiesBlock_regionLow (s : ℕ) (S : Finset (Fin n)) (a b : α)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    copiesBlock t a b (regionLow s t S α X) = Rqc.lowDegree s (embTpowRep t (splitReg S q)) (copiesBlock t a b X) :=
  Rqc.map_lowDegree (π := (parRepA t 0 α).comp (regionRep S)) (σ := embTpowRep t (splitReg S q)) (copiesBlock t a b)
    (fun u Y => by
      rw [coe_embTpowRep, ← embedRegion_eq_embFst_splitReg]
      exact copiesBlock_mulConjL a b (regionRep S u) Y) X

/-- **An eigenvector with a small eigenvalue has low degree.** -/
theorem regionLow_eq_self_of_eigenvector (hq : 1 ≤ q) {S : Finset (Fin n)}
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} {c : ℝ} (h : regionV q t α S (vecE X) = (c : ℂ) • vecE X)
    {s : ℕ} (hc : c < s + 1) : regionLow s t S α X = X :=
  eq_of_copiesBlock fun a b => by
    have := nonempty_region hq S
    rw [copiesBlock_regionLow]
    exact lowDegree_eq_self_of_regionCas_eigenvalue (splitReg S q) (regionCas_copiesBlock hq h a b) hc

/-- **An eigenvector of low degree has a small eigenvalue.** -/
theorem eigenvalue_le_of_regionLow_eq_self (hq : 1 ≤ q) {S : Finset (Fin n)}
    {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} {c : ℝ} (h : regionV q t α S (vecE X) = (c : ℂ) • vecE X)
    (hX : X ≠ 0) {s : ℕ} (hs : regionLow s t S α X = X) : c ≤ 2 * (s : ℝ) ^ 2 := by
  have := nonempty_region hq S
  obtain ⟨a, b, hab⟩ : ∃ a b, copiesBlock t a b X ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hX (eq_of_copiesBlock fun a b => by rw [hne, map_zero])
  exact eigenvalue_le_two_mul_sq_of_lowDegree (splitReg S q) hab (by rw [← copiesBlock_regionLow, hs])
    (regionCas_copiesBlock hq h a b)

/-! ## The operator and its spectral projections -/

theorem regionV_nonneg (S : Finset (Fin n)) : 0 ≤ regionV q t α S := (refAction n q t α).V_nonneg _

theorem isSelfAdjoint_regionV (S : Finset (Fin n)) : IsSelfAdjoint (regionV q t α S) :=
  (refAction n q t α).isSelfAdjoint_V _

theorem isStarProjection_regionVLow (S : Finset (Fin n)) (τ : ℝ) : IsStarProjection (regionVLow q t α S τ) :=
  Rqc.isStarProjection_specLow (isSelfAdjoint_regionV S) τ

/-- Larger thresholds give larger projections. -/
theorem regionVLow_mul_regionVLow (S : Finset (Fin n)) {τ τ' : ℝ} (h : τ ≤ τ') :
    regionVLow q t α S τ * regionVLow q t α S τ' = regionVLow q t α S τ :=
  Rqc.specLow_mul_specLow (isSelfAdjoint_regionV S) h

/-- Larger thresholds give larger projections, in the other order. -/
theorem regionVLow_mul_regionVLow_of_ge (S : Finset (Fin n)) {τ τ' : ℝ} (h : τ ≤ τ') :
    regionVLow q t α S τ' * regionVLow q t α S τ = regionVLow q t α S τ :=
  Rqc.specLow_mul_specLow_of_ge (isSelfAdjoint_regionV S) h

/-- An operator that commutes with `regionV S` commutes with its spectral projections. -/
theorem commute_regionVLow_of_commute {S : Finset (Fin n)} {A : OpSpace n q t α →L[ℂ] OpSpace n q t α}
    (h : Commute A (regionV q t α S)) (τ : ℝ) : Commute A (regionVLow q t α S τ) := Rqc.commute_specLow h τ

/-- An operator that commutes with the infinitesimal action of the matrices on `S` commutes with `regionV S`. -/
theorem commute_regionV_of_forall {S : Finset (Fin n)} {A : OpSpace n q t α →L[ℂ] OpSpace n q t α}
    (h : ∀ M : Matrix (↥S → Fin q) (↥S → Fin q) ℂ, Commute A ((refAction n q t α).rho (embFst (splitReg S q) M))) :
    Commute A (regionV q t α S) :=
  Commute.lieAction_V ((refAction n q t α).commute_casOn_of_forall (splitReg S q) h)

/-- A matrix on the sites `S` is a matrix on every larger set of sites. -/
theorem exists_embFst_splitReg_of_subset {S T : Finset (Fin n)} (h : S ⊆ T)
    (M : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) :
    ∃ N : Matrix (↥T → Fin q) (↥T → Fin q) ℂ, embFst (splitReg T q) N = embFst (splitReg S q) M := by
  obtain ⟨U, hU, rfl⟩ : ∃ U, Disjoint S U ∧ T = S ∪ U :=
    ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
  exact ⟨embFst (unionReg hU q) M, embFst_splitReg_embFst_unionReg hU M⟩

/-- The infinitesimal action of a matrix on `A` commutes with `regionV S` if `A ⊆ S` or `A` and `S` are disjoint. -/
theorem commute_rho_regionV {A S : Finset (Fin n)} (h : A ⊆ S ∨ Disjoint A S) (M : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) :
    Commute ((refAction n q t α).rho (embFst (splitReg A q) M)) (regionV q t α S) := by
  rcases h with h | h
  · obtain ⟨N, hN⟩ := exists_embFst_splitReg_of_subset h M
    rw [← hN]
    exact Commute.lieAction_V ((refAction n q t α).commute_rho_embFst_casOn (splitReg S q) N)
  · exact commute_regionV_of_forall fun N =>
      (refAction n q t α).commute_rho_of_commute (commute_embFst_splitReg h M N)

theorem commute_regionV {S T : Finset (Fin n)} (h : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) :
    Commute (regionV q t α S) (regionV q t α T) := by
  have key : ∀ {A B : Finset (Fin n)}, A ⊆ B ∨ Disjoint A B → Commute (regionV q t α B) (regionV q t α A) := fun h =>
    commute_regionV_of_forall fun M => (commute_rho_regionV h M).symm
  rcases h with h | h | h
  · exact (key (Or.inl h)).symm
  · exact key (Or.inl h)
  · exact (key (Or.inr h)).symm

/-- The projections of nested or disjoint regions commute. -/
theorem commute_regionVLow {S T : Finset (Fin n)} (h : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (τ τ' : ℝ) :
    Commute (regionVLow q t α S τ) (regionVLow q t α T τ') :=
  (commute_regionVLow_of_commute (commute_regionVLow_of_commute (commute_regionV h) τ').symm τ).symm

/-- A unitary on `A` commutes with `regionV S` if `A ⊆ S` or `A` and `S` are disjoint. -/
theorem commute_R_regionV {A S : Finset (Fin n)} (h : A ⊆ S ∨ Disjoint A S) (u : UG (↥A → Fin q)) :
    Commute ((refAction n q t α).R (embFstU (splitReg A q) u) : OpSpace n q t α →L[ℂ] OpSpace n q t α)
      (regionV q t α S) := by
  rcases h with h | h
  · obtain ⟨v, hv⟩ := exists_embFst_splitReg_eq_of_subset h u
    have hv' : embFstU (splitReg A q) u = embFstU (splitReg S q) v := Subtype.ext hv.symm
    rw [hv']
    exact Commute.lieAction_V ((refAction n q t α).commute_R_embFst_casOn (splitReg S q) v)
  · exact commute_regionV_of_forall fun N =>
      (refAction n q t α).commute_R_rho_of_commute (embFstU (splitReg A q) u)
        (commute_embFst_splitReg h (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) N)

/-- **`regionV S` commutes with the projection to low degree on `A`**, if `A ⊆ S` or `A` and `S` are disjoint. -/
theorem commute_regionV_regionLow {A S : Finset (Fin n)} (h : A ⊆ S ∨ Disjoint A S) (s : ℕ) :
    Commute (regionV q t α S) (hsCLM (regionLow s t A α)) := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ]
      Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, ∀ X, vecE (T X) = regionV q t α S (vecE X) :=
    ⟨vecE.symm.toLinearMap ∘ₗ (regionV q t α S : OpSpace n q t α →ₗ[ℂ] OpSpace n q t α) ∘ₗ vecE.toLinearMap,
      fun X => vecE.apply_symm_apply _⟩
  have h1 : ∀ X, T (regionLow s t A α X) = regionLow s t A α (T X) := fun X =>
    Rqc.map_lowDegree (π := (parRepA t 0 α).comp (regionRep A)) (σ := (parRepA t 0 α).comp (regionRep A)) T
      (fun u Y => vecE.injective (by
        rw [hT, ← refAction_R_vecE, ← refAction_R_vecE, hT, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
          (commute_R_regionV h u).eq])) X
  refine Rqc.clm_ext_vecE fun X => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Rqc.hsCLM_vecE, ← hT, ← hT, Rqc.hsCLM_vecE, h1]

theorem commute_regionVLow_regionLow {A S : Finset (Fin n)} (h : A ⊆ S ∨ Disjoint A S) (τ : ℝ) (s : ℕ) :
    Commute (regionVLow q t α S τ) (hsCLM (regionLow s t A α)) :=
  (commute_regionVLow_of_commute (commute_regionV_regionLow h s).symm τ).symm

/-- `regionV S` vanishes on the range of the average over `S`. -/
theorem regionV_vecE_eq_zero {S : Finset (Fin n)} {X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ}
    (hX : regionCE t 0 α S X = X) : regionV q t α S (vecE X) = 0 := by
  refine (refAction n q t α).V_apply_eq_zero_of_fixed (splitReg S q) fun u => ?_
  have h1 := Rqc.inRepCommutant_groupTwirl (haar (↥S → Fin q)) ((parRepA t 0 α).comp (regionRep S)) X u
  have h2 : Rqc.groupTwirl (haar (↥S → Fin q)) ((parRepA t 0 α).comp (regionRep S)) X = X := hX
  rw [h2] at h1
  rw [refAction_R_vecE, h1, Matrix.mul_assoc,
    Rqc.mul_conjTranspose_self_of_mem_unitaryGroup ((parRepA t 0 α).comp (regionRep S) u).2, Matrix.mul_one]

theorem hsCLM_regionCE_eq (A : Finset (Fin n)) :
    hsCLM (regionCE (q := q) t 0 α A) = hsCLM (regionLow 0 t A α) :=
  Rqc.clm_ext_vecE fun X => by rw [Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, regionLow_zero]

/-- The Casimir operator of `S` commutes with the average over a nested or disjoint region, in particular with the gates
inside `S` or outside `S` (`gateCE_eq_regionCE_pair`). -/
theorem commute_regionV_regionCE {S A : Finset (Fin n)} (h : A ⊆ S ∨ S ⊆ A ∨ Disjoint A S) :
    Commute (regionV q t α S) (hsCLM (regionCE t 0 α A)) := by
  have key : A ⊆ S ∨ Disjoint A S → Commute (regionV q t α S) (hsCLM (regionCE t 0 α A)) := fun h => by
    rw [hsCLM_regionCE_eq]
    exact commute_regionV_regionLow h 0
  rcases h with h | h | h
  · exact key (Or.inl h)
  · have h1 : regionV q t α S * hsCLM (regionCE t 0 α A) = 0 := Rqc.clm_ext_vecE fun X => by
      rw [mul_apply_eq_comp, Rqc.hsCLM_vecE, regionV_vecE_eq_zero (siteTw_regionCE_subset_fix (α := α) t 0 h X)]
      rfl
    have h2 : IsSelfAdjoint (hsCLM (regionCE (q := q) t 0 α A)) := by
      rw [hsCLM_regionCE_eq]
      exact (Rqc.IsHSProjection.isStarProjection_hsCLM isHSProjection_regionLow).isSelfAdjoint
    have h3 : hsCLM (regionCE t 0 α A) * regionV q t α S = 0 := by
      have h4 := congrArg star h1
      rw [star_mul, h2.star_eq, (isSelfAdjoint_regionV S).star_eq] at h4
      exact h4.trans (map_zero ContinuousLinearMap.adjoint)
    exact h1.trans h3.symm
  · exact key (Or.inr h)

theorem commute_regionVLow_regionCE {S A : Finset (Fin n)} (h : A ⊆ S ∨ S ⊆ A ∨ Disjoint A S) (τ : ℝ) :
    Commute (regionVLow q t α S τ) (hsCLM (regionCE t 0 α A)) :=
  (commute_regionVLow_of_commute (commute_regionV_regionCE h).symm τ).symm

/-! ## Comparison with averages, with the degree, and with larger regions -/

/-- An operator with `regionV S < s + 1` has degree at most `s` on `S`. -/
theorem regionLow_mul_regionVLow (hq : 1 ≤ q) (S : Finset (Fin n)) {s : ℕ} {τ : ℝ} (h : τ < s + 1) :
    hsCLM (regionLow s t S α) * regionVLow q t α S τ = regionVLow q t α S τ :=
  Rqc.mul_specLow_eq_self (isSelfAdjoint_regionV S) fun c v hv hc => by
    obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
    rw [Rqc.hsCLM_vecE, regionLow_eq_self_of_eigenvector hq hv (hc.trans_lt h)]

/-- An operator of degree at most `s` on `S` has `regionV S ≤ 2 s²`. -/
theorem regionVLow_mul_regionLow (hq : 1 ≤ q) (S : Finset (Fin n)) (s : ℕ) :
    regionVLow q t α S (2 * (s : ℝ) ^ 2) * hsCLM (regionLow s t S α) = hsCLM (regionLow s t S α) :=
  Rqc.specLow_mul_eq_self (isSelfAdjoint_regionV S)
    (Rqc.IsHSProjection.isStarProjection_hsCLM isHSProjection_regionLow).isIdempotentElem
    (commute_regionV_regionLow (Or.inl (Finset.Subset.refl S)) s).symm fun c v hv hPv hv0 => by
      obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective v
      rw [Rqc.hsCLM_vecE] at hPv
      exact eigenvalue_le_of_regionLow_eq_self hq hv (fun h => hv0 (by rw [h, map_zero])) (vecE.injective hPv)

/-- The kernel of `regionV S` is the range of the average over `S`. -/
theorem regionVLow_zero (hq : 1 ≤ q) (S : Finset (Fin n)) :
    regionVLow q t α S 0 = hsCLM (regionCE t 0 α S) := by
  rw [hsCLM_regionCE_eq]
  have h1 := regionVLow_mul_regionLow (t := t) (α := α) hq S 0
  have h2 : (2 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
  rw [h2] at h1
  have h3 := regionLow_mul_regionVLow (t := t) (α := α) hq S (s := 0) (τ := 0) (by norm_num)
  rw [← h3, ← (commute_regionVLow_regionLow (Or.inl (Finset.Subset.refl S)) 0 0).eq, h1]

/-- **Growth with the region.** If `S ⊆ T`, then `regionV S ≤ q^(2 |T \ S|) regionV T`. -/
theorem regionV_le_of_subset (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) :
    regionV q t α S ≤ ((q : ℝ) ^ (2 * (T \ S).card)) • regionV q t α T := by
  obtain ⟨U, hU, hTU⟩ : ∃ U, Disjoint S U ∧ T = S ∪ U :=
    ⟨T \ S, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset h).symm⟩
  have hc : T \ S = U := by rw [hTU, Finset.union_sdiff_cancel_left hU]
  rw [hc]
  subst hTU
  have := nonempty_region hq U
  have h1 := (refAction n q t α).V_nestEquiv_le (splitReg (S ∪ U) q) (unionReg hU q)
  have h2 : (refAction n q t α).V (nestEquiv (splitReg (S ∪ U) q) (unionReg hU q)) = regionV q t α S := by
    simp only [regionV, LieAction.V, LieAction.casOn_eq_sum, ← embFst_embFst, embFst_splitReg_embFst_unionReg]
  have h3 : ((Fintype.card (Rqc.SiteReg U q) : ℝ)) ^ 2 = (q : ℝ) ^ (2 * U.card) := by
    rw [Rqc.card_SiteReg, Nat.cast_pow, ← pow_mul, mul_comm]
  rw [h2, h3] at h1
  refine h1.trans_eq ?_
  exact Complex.coe_smul _ _

/-- **The degree of a smaller region is not larger**: if `S ⊆ T` and `regionV T ≤ τ`, then `regionV S ≤ 2 (1 + τ)²`. -/
theorem regionVLow_of_subset (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) {τ : ℝ} (hτ : 0 ≤ τ) :
    regionVLow q t α S (2 * (1 + τ) ^ 2) * regionVLow q t α T τ = regionVLow q t α T τ := by
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊τ⌋₊ := ⟨_, rfl⟩
  have h0 : τ < s + 1 := by
    rw [hs]
    exact Nat.lt_floor_add_one τ
  have h1 : (s : ℝ) ≤ 1 + τ := by
    rw [hs]
    linarith only [Nat.floor_le hτ]
  have h2 : hsCLM (regionLow s t S α) * hsCLM (regionLow s t T α) = hsCLM (regionLow (q := q) s t T α) :=
    Rqc.clm_ext_vecE fun X => by
      rw [mul_apply_eq_comp, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, regionLow_of_subset hq h X]
  have h3 := regionLow_mul_regionVLow (t := t) (α := α) hq T h0
  have h4 : hsCLM (regionLow s t S α) * regionVLow q t α T τ = regionVLow q t α T τ := by
    rw [← h3, ← mul_assoc, h2]
  have h5 : regionVLow q t α S (2 * (s : ℝ) ^ 2) * regionVLow q t α T τ = regionVLow q t α T τ := by
    rw [← h4, ← mul_assoc, regionVLow_mul_regionLow hq S s]
  have h6 : 2 * (s : ℝ) ^ 2 ≤ 2 * (1 + τ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s) h1 2) (by norm_num)
  rw [← h5, ← mul_assoc, regionVLow_mul_regionVLow_of_ge S h6]

end StrongKDesign

end
