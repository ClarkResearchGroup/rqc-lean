import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy
import Designs.Weak.Relative.HigherMoments.OneCopy.GroupStates
import RqcLean.Haar.Weingarten.RowOverlap
import RqcLean.Matrix.HilbertSchmidt.OffDiagonal
import RqcLean.Matrix.Projections.Resolvent

/-!
# The Casimir operator and the contractions of a region, on copies with a reference

Maps on operators on `t` copies act on operators on `t` copies and a reference block by block. This file transfers the
facts on the Casimir operator and on the contractions of a region from `RqcLean/Haar/Weingarten/RowOverlap.lean` to
the situation with a reference.

## Main definitions

* `blockLift α Φ`: the map `Φ` on every block of the reference; `refKron α A`: the matrix `A ⊗ 1`.
* For a region `g` of dimension `N = q^|g|`: `refCas t α g`, the Casimir operator divided by `N`; `pairOv t α g r`, the
  contraction of row copy `r` with column copy `r`; `rowOv t α g r`, the sum of the contractions of row copy `r` with
  all column copies; `allOv t α g`, the sum of all contractions.

## Main results

* `isPosGenerator_refCas`, `hsRe_refCas_le`: `refCas` is a generator in the sense of `Rqc.IsPosGenerator`, and at most
  `(5/2) s` on operators of degree at most `s`, for `4 t² ≤ N`;
* `refCas_regionCE_comm`, `refCas_regionLow_comm`, `refCas_pairOv_comm`, `refCas_submatrix_swapCopies`: it commutes
  with averages, projections to low degree and contractions for equal or disjoint regions, and with exchanging copies;
* **`sum_hsRe_rowOv_ge`**: the sum over `r` of the means of `rowOv t α g r` is at least `t - t (t - 1) / N` minus half
  of the mean of `refCas t α g`;
* **`gramTriple_listComp`**: `pairOv`, `rowOv` and `allOv` are the three corners of one positive map, so products of
  these maps preserve `Rqc.GramTriple`; `hsN_listComp_allOv_le` bounds the norm of the products of the third map;
* **`pullMap_firstCopy_eq_pairOv`**: the average of the region `g` in the first copy is `pairOv _ α g 0`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsRe)

variable {n q t : ℕ} {α : Type*}

local notation "MatC" => Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ
local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Maps that act on every block of the reference -/

section Lift

/-- Two operators are equal if all their blocks are equal. -/
theorem ext_copiesBlock {X Y : MatA} (h : ∀ a b, copiesBlock t a b X = copiesBlock t a b Y) : X = Y := by
  ext x y
  obtain ⟨⟨J, z⟩, a⟩ := x
  obtain ⟨⟨K, z'⟩, b⟩ := y
  obtain rfl : z = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : z' = Fin.elim0 := Subsingleton.elim _ _
  exact congrFun (congrFun (h a b) J) K

variable (α) in
/-- The map that applies `Φ` to every block of the reference. -/
def blockLift (Φ : MatC →ₗ[ℂ] MatC) : MatA →ₗ[ℂ] MatA where
  toFun X := Matrix.of fun x y => Φ (copiesBlock t x.2 y.2 X) x.1.1 y.1.1
  map_add' X Y := by
    ext x y
    simp only [Matrix.of_apply, map_add, Matrix.add_apply]
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply, map_smul, Matrix.smul_apply, RingHom.id_apply]

theorem copiesBlock_blockLift (Φ : MatC →ₗ[ℂ] MatC) (X : MatA) (a b : α) :
    copiesBlock t a b (blockLift α Φ X) = Φ (copiesBlock t a b X) := rfl

theorem blockLift_comm {Φ Ψ : MatC →ₗ[ℂ] MatC} (h : ∀ M, Φ (Ψ M) = Ψ (Φ M)) (X : MatA) :
    blockLift α Φ (blockLift α Ψ X) = blockLift α Ψ (blockLift α Φ X) :=
  ext_copiesBlock fun a b => h (copiesBlock t a b X)

section Trace

variable [Fintype α]

/-- The pairing `tr (Xᴴ Y)` is the sum over the blocks. -/
theorem trace_eq_sum_copiesBlock (X Y : MatA) :
    (Xᴴ * Y).trace = ∑ a : α, ∑ b : α, ((copiesBlock t a b X)ᴴ * copiesBlock t a b Y).trace := by
  let f : α → (Fin t → Reg n q) → α → (Fin t → Reg n q) → ℂ := fun a J b K =>
    star (X ((J, Fin.elim0), a) ((K, Fin.elim0), b)) * Y ((J, Fin.elim0), a) ((K, Fin.elim0), b)
  have h1 : (Xᴴ * Y).trace = ∑ b, ∑ K, ∑ a, ∑ J, f a J b K := by
    refine (sum_preg_ref α t fun y => (Xᴴ * Y) y y).trans ?_
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun K _ => ?_
    rw [Matrix.mul_apply]
    exact sum_preg_ref α t fun x => Xᴴ ((K, Fin.elim0), b) x * Y x ((K, Fin.elim0), b)
  have h2 : ∀ a b, ((copiesBlock t a b X)ᴴ * copiesBlock t a b Y).trace = ∑ K, ∑ J, f a J b K := fun a b =>
    Finset.sum_congr rfl fun K _ => Matrix.mul_apply
  simp only [h2]
  rw [h1]
  refine Eq.trans ?_ Finset.sum_comm
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem hsRe_eq_sum_copiesBlock (X Y : MatA) :
    hsRe X Y = ∑ a : α, ∑ b : α, hsRe (copiesBlock t a b X) (copiesBlock t a b Y) := by
  unfold Rqc.hsRe
  rw [trace_eq_sum_copiesBlock, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]

theorem trace_blockLift {Φ : MatC →ₗ[ℂ] MatC} (h : ∀ M N, ((Φ M)ᴴ * N).trace = (Mᴴ * Φ N).trace) (X Y : MatA) :
    ((blockLift α Φ X)ᴴ * Y).trace = (Xᴴ * blockLift α Φ Y).trace := by
  rw [trace_eq_sum_copiesBlock, trace_eq_sum_copiesBlock]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    h (copiesBlock t a b X) (copiesBlock t a b Y)

theorem isHSProjection_blockLift {Φ : MatC →ₗ[ℂ] MatC} (h : Rqc.IsHSProjection Φ) :
    Rqc.IsHSProjection (blockLift α Φ) where
  idem X := ext_copiesBlock fun a b => h.idem (copiesBlock t a b X)
  trace_symm := trace_blockLift h.trace_symm

theorem hsRe_blockLift_nonneg {Φ : MatC →ₗ[ℂ] MatC} (h : ∀ M, 0 ≤ hsRe M (Φ M)) (X : MatA) :
    0 ≤ hsRe X (blockLift α Φ X) := by
  rw [hsRe_eq_sum_copiesBlock]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h _

theorem hsRe_blockLift_le {Φ : MatC →ₗ[ℂ] MatC} {c : ℝ} (h : ∀ M, hsRe M (Φ M) ≤ c * hsRe M M) (X : MatA) :
    hsRe X (blockLift α Φ X) ≤ c * hsRe X X := by
  rw [hsRe_eq_sum_copiesBlock, hsRe_eq_sum_copiesBlock X X, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => h _

end Trace

/-! ## Matrices on the copies, with the identity on the reference -/

variable [DecidableEq α]

variable (α) in
/-- The matrix `A ⊗ 1` for a matrix `A` on the copies. -/
def refKron (A : MatC) : MatA := Matrix.of fun x y => A x.1.1 y.1.1 * (1 : Matrix α α ℂ) x.2 y.2

theorem conjTranspose_refKron (A : MatC) : (refKron α A)ᴴ = refKron α Aᴴ := by
  ext x y
  have h1 : star ((1 : Matrix α α ℂ) y.2 x.2) = (1 : Matrix α α ℂ) x.2 y.2 := by
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_one]
  change star (A y.1.1 x.1.1 * (1 : Matrix α α ℂ) y.2 x.2) = star (A y.1.1 x.1.1) * (1 : Matrix α α ℂ) x.2 y.2
  rw [star_mul', h1]

variable [Fintype α]

theorem copiesBlock_refKron_mul (A : MatC) (X : MatA) (a b : α) :
    copiesBlock t a b (refKron α A * X) = A * copiesBlock t a b X := by
  ext J K
  rw [copiesBlock_apply, Matrix.mul_apply, sum_preg_ref, Finset.sum_eq_single a, Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun J' _ => ?_
    have h1 : A J J' * (1 : Matrix α α ℂ) a a = A J J' := by rw [Matrix.one_apply_eq, mul_one]
    exact congrArg (· * X ((J', Fin.elim0), a) ((K, Fin.elim0), b)) h1
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun J' _ => ?_
    have h1 : A J J' * (1 : Matrix α α ℂ) a a' = 0 := by rw [Matrix.one_apply_ne ha'.symm, mul_zero]
    exact mul_eq_zero_of_left h1 _
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem copiesBlock_mul_refKron (B : MatC) (X : MatA) (a b : α) :
    copiesBlock t a b (X * refKron α B) = copiesBlock t a b X * B := by
  ext J K
  rw [copiesBlock_apply, Matrix.mul_apply, sum_preg_ref, Finset.sum_eq_single b, Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun K' _ => ?_
    have h1 : B K' K * (1 : Matrix α α ℂ) b b = B K' K := by rw [Matrix.one_apply_eq, mul_one]
    exact congrArg (X ((J, Fin.elim0), a) ((K', Fin.elim0), b) * ·) h1
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun K' _ => ?_
    have h1 : B K' K * (1 : Matrix α α ℂ) b' b = 0 := by rw [Matrix.one_apply_ne hb', mul_zero]
    exact mul_eq_zero_of_right _ h1
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A sum of terms `A M Bᴴ` becomes a sum of terms `(A ⊗ 1) X (B ⊗ 1)ᴴ`. -/
theorem blockLift_kraus {κ : Type*} [Fintype κ] {c : ℂ} {A B : κ → MatC} {Φ : MatC →ₗ[ℂ] MatC}
    (h : ∀ M, Φ M = c • ∑ p, A p * M * (B p)ᴴ) (X : MatA) :
    blockLift α Φ X = c • ∑ p, refKron α (A p) * X * (refKron α (B p))ᴴ := by
  refine ext_copiesBlock fun a b => ?_
  rw [copiesBlock_blockLift, h, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjTranspose_refKron, copiesBlock_mul_refKron, copiesBlock_refKron_mul]

/-- A map that commutes with conjugation by `u^{⊗t}` does so with a reference. -/
theorem blockLift_conj {A : Finset (Fin n)} {Φ : MatC →ₗ[ℂ] MatC} (u : UG (↥A → Fin q))
    (h : ∀ M, Φ ((embTpowRep t (regionSplit A) u : MatC) * M * (embTpowRep t (regionSplit A) u : MatC)ᴴ) =
      (embTpowRep t (regionSplit A) u : MatC) * Φ M * (embTpowRep t (regionSplit A) u : MatC)ᴴ) (X : MatA) :
    blockLift α Φ (((parRepA t 0 α).comp (regionRep A) u : MatA) * X * ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ) =
      ((parRepA t 0 α).comp (regionRep A) u : MatA) * blockLift α Φ X *
        ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ := by
  refine ext_copiesBlock fun a b => ?_
  rw [copiesBlock_blockLift, copiesBlock_conj, h, copiesBlock_conj, copiesBlock_blockLift]

end Lift

/-! ## Relabelling the copies -/

/-- The relabelling of the basis that exchanges the copies `c` and `c'`. -/
def swapCopies (t : ℕ) (α : Type*) (c c' : Fin t) : PReg n q t 0 × α ≃ PReg n q t 0 × α :=
  Equiv.prodCongr (Equiv.prodCongr (Equiv.arrowCongr (Equiv.swap c c') (Equiv.refl _)) (Equiv.refl _)) (Equiv.refl _)

/-- The blocks after two copies are exchanged. -/
theorem copiesBlock_submatrix_swapCopies (c c' : Fin t) (X : MatA) (a b : α) :
    copiesBlock t a b (X.submatrix (swapCopies t α c c') (swapCopies t α c c')) =
      (copiesBlock t a b X).submatrix (Equiv.arrowCongr (Equiv.swap c c') (Equiv.refl (Reg n q)))
        (Equiv.arrowCongr (Equiv.swap c c') (Equiv.refl (Reg n q))) := rfl

/-- Relabelling the basis does not change the pairing. -/
theorem hsRe_submatrix_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (X Y : Matrix ι ι ℂ) :
    hsRe (X.submatrix e e) (Y.submatrix e e) = hsRe X Y := by
  unfold Rqc.hsRe
  rw [conjTranspose_submatrix, Rqc.submatrix_mul_submatrix_equiv, Rqc.trace_submatrix_equiv]

/-! ## The maps for a region -/

/-- Matrices on disjoint regions commute. -/
theorem commute_embFst_regionSplit {A B : Finset (Fin n)} (h : Disjoint A B)
    (M : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) (N : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    Commute (embFst (regionSplit A) M) (embFst (regionSplit B) N) := by
  rw [← embedRegion_eq_embFst, ← embedRegion_eq_embFst]
  exact embedRegion_comm_of_disjoint h M N

/-- The Casimir operator of `g` commutes with conjugation by unitaries on a region inside `g` or disjoint from `g`. -/
theorem regionCas_conj_regionSplit {A g : Finset (Fin n)} (h : A ⊆ g ∨ Disjoint A g) (u : UG (↥A → Fin q)) (M : MatC) :
    regionCas (regionSplit g)
        ((embTpowRep t (regionSplit A) u : MatC) * M * (embTpowRep t (regionSplit A) u : MatC)ᴴ) =
      (embTpowRep t (regionSplit A) u : MatC) * regionCas (regionSplit g) M *
        (embTpowRep t (regionSplit A) u : MatC)ᴴ := by
  rw [coe_embTpowRep]
  rcases h with h | h
  · obtain ⟨v, hv⟩ := exists_regionRep_eq_of_subset h u
    have e : embFst (regionSplit g) (v : Matrix (↥g → Fin q) (↥g → Fin q) ℂ) =
        embFst (regionSplit A) (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) := by
      rw [← embedRegion_eq_embFst, ← embedRegion_eq_embFst]
      exact congrArg Subtype.val hv
    rw [← e]
    exact regionCas_conj (regionSplit g) (embFstU (regionSplit g) v).2 v.2
      (fun M => by rw [coe_embFstU, ← embFst_conjTranspose, ← embFst_mul, ← embFst_mul]) M
  · have hg : embFst (regionSplit A) (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) ∈
        Matrix.unitaryGroup (Reg n q) ℂ := (embFstU (regionSplit A) u).2
    exact regionCas_conj (regionSplit g) hg (one_mem _) (fun M => by
      rw [(commute_embFst_regionSplit h _ M).eq, Matrix.mul_assoc, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hg,
        Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]) M

section Region

variable (t α)

/-- The Casimir operator of the region `g` on `t` copies with a reference, divided by the dimension of the region. -/
def refCas (g : Finset (Fin n)) : MatA →ₗ[ℂ] MatA :=
  (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) • blockLift α (regionCas (regionSplit g))

/-- The contraction of the region `g` between row copy `r` and column copy `r`. -/
def pairOv (g : Finset (Fin n)) (r : Fin t) : MatA →ₗ[ℂ] MatA := blockLift α (regionPairProj (regionSplit g) r r)

/-- The sum of the contractions of the region `g` between row copy `r` and all column copies. -/
def rowOv (g : Finset (Fin n)) (r : Fin t) : MatA →ₗ[ℂ] MatA := blockLift α (rowOverlap (regionSplit g) r)

/-- The sum of the contractions of the region `g` between all row copies and all column copies. -/
def allOv (g : Finset (Fin n)) : MatA →ₗ[ℂ] MatA := blockLift α (∑ r, rowOverlap (regionSplit g) r)

variable {t α} [Fintype α] [DecidableEq α] {g : Finset (Fin n)}

/-! ### The Casimir operator -/

/-- The Casimir operator is a generator of positive maps. -/
theorem isPosGenerator_refCas (g : Finset (Fin n)) : Rqc.IsPosGenerator (refCas (q := q) t α g) := by
  obtain ⟨K, hK⟩ : ∃ K : MatC, K = ∑ p, regionLie (regionSplit g) p * (regionLie (regionSplit g) p)ᴴ := ⟨_, rfl⟩
  have hKs : Kᴴ = K := by
    rw [hK, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h : Rqc.IsPosGenerator (blockLift (t := t) α (regionCas (regionSplit (q := q) g))) :=
    Rqc.IsPosGenerator.of_kraus (K := refKron α K) (by rw [conjTranspose_refKron, hKs])
      (fun p => refKron α (regionLie (regionSplit g) p))
      (fun X => ext_copiesBlock fun a b => by
        rw [copiesBlock_blockLift, regionCas_eq_kraus, ← hK, map_sub, map_add, copiesBlock_refKron_mul,
          copiesBlock_mul_refKron, map_smul, map_sum]
        congr 2
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [conjTranspose_refKron, copiesBlock_mul_refKron, copiesBlock_refKron_mul])
      (trace_blockLift (trace_regionCas _)) (hsRe_blockLift_nonneg (hsRe_regionCas_nonneg _))
  exact h.smul (inv_nonneg.2 (Nat.cast_nonneg _))

omit [DecidableEq α] in
/-- The mean of the Casimir operator. -/
theorem hsRe_refCas (g : Finset (Fin n)) (X : MatA) : hsRe X (refCas t α g X) =
    (Fintype.card (↥g → Fin q) : ℝ)⁻¹ * hsRe X (blockLift α (regionCas (regionSplit g)) X) := by
  rw [refCas, LinearMap.smul_apply, Rqc.hsRe_smul_right]

theorem refCas_conj {A : Finset (Fin n)} (h : A ⊆ g ∨ Disjoint A g) (u : UG (↥A → Fin q)) (X : MatA) :
    refCas t α g (((parRepA t 0 α).comp (regionRep A) u : MatA) * X * ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ) =
      ((parRepA t 0 α).comp (regionRep A) u : MatA) * refCas t α g X *
        ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ := by
  rw [refCas, LinearMap.smul_apply, LinearMap.smul_apply, blockLift_conj u (regionCas_conj_regionSplit h u),
    Matrix.mul_smul, Matrix.smul_mul]

/-- The Casimir operator of `g` commutes with the average over a region inside `g` or disjoint from `g`. -/
theorem refCas_regionCE_comm {A : Finset (Fin n)} (h : A ⊆ g ∨ Disjoint A g) (X : MatA) :
    refCas t α g (regionCE t 0 α A X) = regionCE t 0 α A (refCas t α g X) :=
  Rqc.map_groupTwirl (haar (↥A → Fin q)) (π := (parRepA t 0 α).comp (regionRep A))
    (σ := (parRepA t 0 α).comp (regionRep A)) (refCas t α g) (fun u Y => refCas_conj h u Y) X

/-- The Casimir operator of `g` commutes with the projection to low degree of an equal or disjoint region. -/
theorem refCas_regionLow_comm {A : Finset (Fin n)} (h : A ⊆ g ∨ Disjoint A g) (s : ℕ) (X : MatA) :
    refCas t α g (regionLow s t A α X) = regionLow s t A α (refCas t α g X) :=
  Rqc.map_lowDegree (π := (parRepA t 0 α).comp (regionRep A)) (σ := (parRepA t 0 α).comp (regionRep A))
    (refCas t α g) (fun u Y => refCas_conj h u Y) X

omit [Fintype α] [DecidableEq α] in
/-- The Casimir operator of `g` commutes with the contractions of an equal or disjoint region. -/
theorem refCas_pairOv_comm {A : Finset (Fin n)} (h : A = g ∨ Disjoint A g) (r : Fin t) (X : MatA) :
    pairOv t α A r (refCas t α g X) = refCas t α g (pairOv t α A r X) := by
  rw [refCas, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  congr 1
  change blockLift α (regionPairProj (regionSplit A) r r) (blockLift α (regionCas (regionSplit g)) X) =
    blockLift α (regionCas (regionSplit g)) (blockLift α (regionPairProj (regionSplit A) r r) X)
  refine blockLift_comm (fun M => ?_) X
  rcases h with h | h
  · subst h
    exact regionPairProj_regionCas_comm _ r r M
  · exact regionPairProj_regionCas_comm_of_commute (commute_embFst_regionSplit h.symm) r r M

omit [Fintype α] [DecidableEq α] in
/-- The Casimir operator commutes with exchanging copies. -/
theorem refCas_submatrix_swapCopies (c c' : Fin t) (X : MatA) :
    refCas t α g (X.submatrix (swapCopies t α c c') (swapCopies t α c c')) =
      (refCas t α g X).submatrix (swapCopies t α c c') (swapCopies t α c c') := by
  have h : blockLift α (regionCas (regionSplit g)) (X.submatrix (swapCopies t α c c') (swapCopies t α c c')) =
      (blockLift α (regionCas (regionSplit g)) X).submatrix (swapCopies t α c c') (swapCopies t α c c') :=
    ext_copiesBlock fun a b => by
      rw [copiesBlock_blockLift, copiesBlock_submatrix_swapCopies, copiesBlock_submatrix_swapCopies,
        regionCas_submatrix, copiesBlock_blockLift]
  rw [refCas, LinearMap.smul_apply, LinearMap.smul_apply, h]
  rfl

/-- **The Casimir operator on operators of degree at most `s`** is at most `(5/2) s`, for `4 t² ≤ q^|g|`. -/
theorem hsRe_refCas_le {s : ℕ} (hst : s ≤ t) (ht : 1 ≤ t) (hN : 4 * t ^ 2 ≤ Fintype.card (↥g → Fin q)) {X : MatA}
    (hX : regionLow s t g α X = X) : hsRe X (refCas t α g X) ≤ 5 / 2 * s * hsRe X X := by
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = Fintype.card (↥g → Fin q) := ⟨_, rfl⟩
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht'
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hN' : 4 * (t : ℝ) ^ 2 ≤ N := by
    rw [hNdef]
    exact_mod_cast hN
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN'
  have h1 : hsRe X (blockLift α (regionCas (regionSplit g)) X) ≤
      (2 * s * N + 2 * s * ((s : ℝ) - 1)) * hsRe X X := by
    rw [hsRe_eq_sum_copiesBlock, hsRe_eq_sum_copiesBlock X X, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have h2 : Rqc.lowDegree s (embTpowRep t (regionSplit g)) (copiesBlock t a b X) = copiesBlock t a b X := by
      rw [← Rqc.map_lowDegree (π := (parRepA t 0 α).comp (regionRep g)) (copiesBlock t a b)
        (fun u Y => copiesBlock_conj g α t a b u Y) X]
      exact congrArg (copiesBlock t a b) hX
    rw [hNdef]
    exact hsRe_regionCas_le_of_lowDegree (regionSplit g) h2
  have h2 : 2 * (s : ℝ) * N + 2 * s * ((s : ℝ) - 1) ≤ 5 / 2 * s * N := by
    have h4 : (t : ℝ) ≤ t ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left ht' (zero_le_one.trans ht')
      rw [mul_one, ← sq] at h5
      exact h5
    have h5 : 2 * ((s : ℝ) - 1) ≤ 1 / 2 * N := by linarith only [h4, hN', hst']
    have h6 := mul_le_mul_of_nonneg_left h5 hs0
    linarith only [h6]
  have hx : 0 ≤ hsRe X X := Rqc.hsRe_self_nonneg X
  rw [hsRe_refCas, ← hNdef, inv_mul_le_iff₀ hN0]
  refine (h1.trans (mul_le_mul_of_nonneg_right h2 hx)).trans (le_of_eq ?_)
  ring

/-! ### The overlaps -/

omit [DecidableEq α] in
theorem trace_rowOv (g : Finset (Fin n)) (r : Fin t) (X Y : MatA) :
    ((rowOv t α g r X)ᴴ * Y).trace = (Xᴴ * rowOv t α g r Y).trace := trace_blockLift (trace_rowOverlap _ r) X Y

omit [DecidableEq α] in
theorem hsRe_rowOv_nonneg (g : Finset (Fin n)) (r : Fin t) (X : MatA) : 0 ≤ hsRe X (rowOv t α g r X) :=
  hsRe_blockLift_nonneg (hsRe_rowOverlap_nonneg _ r) X

omit [DecidableEq α] in
theorem hsRe_rowOv_le (hN : 0 < Fintype.card (↥g → Fin q)) (r : Fin t) (X : MatA) :
    hsRe X (rowOv t α g r X) ≤ (1 + ((t : ℝ) - 1) / Fintype.card (↥g → Fin q)) * hsRe X X :=
  hsRe_blockLift_le (hsRe_rowOverlap_le _ hN r) X

omit [Fintype α] [DecidableEq α] in
/-- The overlaps of disjoint regions commute. -/
theorem rowOv_comm {A : Finset (Fin n)} (h : Disjoint A g) (r r' : Fin t) (X : MatA) :
    rowOv t α A r (rowOv t α g r' X) = rowOv t α g r' (rowOv t α A r X) :=
  blockLift_comm (rowOverlap_comm_of_commute (commute_embFst_regionSplit h) r r') X

omit [DecidableEq α] in
/-- **The sum of the means of the overlaps of all row copies.** -/
theorem sum_hsRe_rowOv_ge (hN : 0 < Fintype.card (↥g → Fin q)) (X : MatA) :
    ((t : ℝ) - t * (t - 1) / Fintype.card (↥g → Fin q)) * hsRe X X ≤
      ∑ r, hsRe X (rowOv t α g r X) + 1 / 2 * hsRe X (refCas t α g X) := by
  have h1 : ∑ r, hsRe X (rowOv t α g r X) =
      ∑ a : α, ∑ b : α, ∑ r, hsRe (copiesBlock t a b X) (rowOverlap (regionSplit g) r (copiesBlock t a b X)) := by
    have h2 : ∀ r, hsRe X (rowOv t α g r X) = ∑ a : α, ∑ b : α,
        hsRe (copiesBlock t a b X) (rowOverlap (regionSplit g) r (copiesBlock t a b X)) := fun r =>
      hsRe_eq_sum_copiesBlock X _
    simp only [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 : 1 / 2 * hsRe X (refCas t α g X) = ∑ a : α, ∑ b : α,
      1 / (2 * (Fintype.card (↥g → Fin q) : ℝ)) *
        hsRe (copiesBlock t a b X) (regionCas (regionSplit g) (copiesBlock t a b X)) := by
    rw [hsRe_refCas, hsRe_eq_sum_copiesBlock]
    simp only [← Finset.mul_sum, copiesBlock_blockLift]
    ring
  rw [h1, h3, hsRe_eq_sum_copiesBlock X X, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => le_sum_hsRe_rowOverlap (regionSplit g) hN (copiesBlock t a b X)

omit [DecidableEq α] in
/-- The mean of the overlap of a row copy after two copies are exchanged. -/
theorem hsRe_rowOv_submatrix_swapCopies (g : Finset (Fin n)) (c c' r : Fin t) (X : MatA) :
    hsRe (X.submatrix (swapCopies t α c c') (swapCopies t α c c'))
        (rowOv t α g r (X.submatrix (swapCopies t α c c') (swapCopies t α c c'))) =
      hsRe X (rowOv t α g (Equiv.swap c c' r) X) := by
  have h : rowOv t α g r (X.submatrix (swapCopies t α c c') (swapCopies t α c c')) =
      (rowOv t α g (Equiv.swap c c' r) X).submatrix (swapCopies t α c c') (swapCopies t α c c') :=
    ext_copiesBlock fun a b => by
      rw [rowOv, copiesBlock_blockLift, copiesBlock_submatrix_swapCopies, copiesBlock_submatrix_swapCopies,
        rowOverlap_submatrix, rowOv, copiesBlock_blockLift]
  rw [h, hsRe_submatrix_relabel]

/-! ### The three corners of one positive map -/

/-- One step of `gramTriple_listComp`. -/
theorem gramTriple_step {A Z B : MatA} (h : Rqc.GramTriple A Z B) (g : Finset (Fin n)) (r : Fin t) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Rqc.GramTriple ((pairOv t α g r + (ε : ℂ) • LinearMap.id : MatA →ₗ[ℂ] MatA) A)
      ((rowOv t α g r + (ε : ℂ) • LinearMap.id : MatA →ₗ[ℂ] MatA) Z)
      ((allOv t α g + (ε : ℂ) • LinearMap.id : MatA →ₗ[ℂ] MatA) B) := by
  have hc : (Fintype.card (↥g → Fin q) : ℂ)⁻¹ = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  have h1 : pairOv t α g r A = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ p : (↥g → Fin q) × (↥g → Fin q),
      refKron α (regionUnit (regionSplit g) r p.1 p.2) * A * (refKron α (regionUnit (regionSplit g) r p.1 p.2))ᴴ := by
    rw [← hc]
    exact blockLift_kraus (fun M => regionPairProj_self_eq_sum (regionSplit g) r M) A
  have h2 : rowOv t α g r Z = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ p : (↥g → Fin q) × (↥g → Fin q),
      refKron α (regionUnit (regionSplit g) r p.1 p.2) * Z * (refKron α (regionLie (regionSplit g) p))ᴴ := by
    rw [← hc]
    exact blockLift_kraus (fun M => rowOverlap_eq_sum (regionSplit g) r M) Z
  have h3 : allOv t α g B = (((Fintype.card (↥g → Fin q) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ p : (↥g → Fin q) × (↥g → Fin q),
      refKron α (regionLie (regionSplit g) p) * B * (refKron α (regionLie (regionSplit g) p))ᴴ := by
    rw [← hc]
    exact blockLift_kraus (fun M => by rw [LinearMap.sum_apply, sum_rowOverlap_eq_sum]) B
  have h4 : Rqc.GramTriple (pairOv t α g r A) (rowOv t α g r Z) (allOv t α g B) := by
    rw [h1, h2, h3]
    exact (h.kraus Finset.univ (fun p : (↥g → Fin q) × (↥g → Fin q) =>
      refKron α (regionUnit (regionSplit g) r p.1 p.2)) fun p => refKron α (regionLie (regionSplit g) p)).smul
        (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (↥g → Fin q))))
  exact h4.add (h.smul hε)

/-- **Products of the three maps preserve positivity of the block matrix.** -/
theorem gramTriple_listComp {X : MatA} (hX : X.PosSemidef) (r : Fin t) {ε : Finset (Fin n) → ℝ} (hε : ∀ g, 0 ≤ ε g)
    (l : List (Finset (Fin n))) :
    Rqc.GramTriple (Rqc.listComp (fun g => pairOv t α g r + (ε g : ℂ) • LinearMap.id) l X)
      (Rqc.listComp (fun g => rowOv t α g r + (ε g : ℂ) • LinearMap.id) l X)
      (Rqc.listComp (fun g => allOv t α g + (ε g : ℂ) • LinearMap.id) l X) := by
  induction l with
  | nil => exact Rqc.gramTriple_self hX
  | cons g l ih =>
    rw [Rqc.listComp_cons, Rqc.listComp_cons, Rqc.listComp_cons]
    exact gramTriple_step ih g r (hε g)

omit [DecidableEq α] in
/-- The sum of all contractions has norm at most `t²`. -/
theorem hsN_allOv_add_le (g : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : MatA) :
    hsN ((allOv t α g + (ε : ℂ) • LinearMap.id : MatA →ₗ[ℂ] MatA) X) ≤ ((t : ℝ) ^ 2 + 1) ^ 2 * hsN X := by
  have hs : ∀ M N : MatC, (((∑ r, rowOverlap (regionSplit g) r) M)ᴴ * N).trace =
      (Mᴴ * (∑ r, rowOverlap (regionSplit g) r) N).trace := fun M N => by
    simp only [LinearMap.sum_apply, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
      trace_rowOverlap]
  have hf : ∀ M : MatC, hsRe M ((∑ r, rowOverlap (regionSplit g) r) M) =
      ∑ r, ∑ s, hsRe M (regionPairProj (regionSplit g) r s M) := fun M => by
    rw [LinearMap.sum_apply, ← hsReHom_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => hsRe_rowOverlap (regionSplit g) r M
  have h0 : ∀ Y : MatA, 0 ≤ hsRe Y (allOv t α g Y) := hsRe_blockLift_nonneg fun M => by
    rw [hf]
    exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
      Rqc.hsRe_proj_nonneg (isHSProjection_regionPairProj _ r s) M
  have h1 : ∀ Y : MatA, hsRe Y (allOv t α g Y) ≤ (t : ℝ) ^ 2 * hsRe Y Y := hsRe_blockLift_le fun M => by
    rw [hf]
    refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ =>
      Rqc.hsRe_proj_le (isHSProjection_regionPairProj (regionSplit g) r s) M).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hform : ∀ Y : MatA, hsRe Y ((allOv t α g + (ε : ℂ) • LinearMap.id : MatA →ₗ[ℂ] MatA) Y) =
      hsRe Y (allOv t α g Y) + ε * hsRe Y Y := fun Y => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Rqc.hsRe_add_right, Rqc.hsRe_smul_right]
  have hle : ∀ Y : MatA, hsRe Y ((allOv t α g + (ε : ℂ) • LinearMap.id : MatA →ₗ[ℂ] MatA) Y) ≤
      ((t : ℝ) ^ 2 + 1) * hsRe Y Y :=
    fun Y => by
      have h2 := mul_le_mul_of_nonneg_right hε1 (Rqc.hsRe_self_nonneg Y)
      rw [hform]
      linarith only [h1 Y, h2]
  refine Rqc.hsRe_map_le_sq_of_form_le (W := allOv t α g + (ε : ℂ) • LinearMap.id) (fun Y Z => ?_) (fun Y => ?_)
    (by positivity) (hle X) (hle _)
  · have h3 : ((allOv t α g Y)ᴴ * Z).trace = (Yᴴ * allOv t α g Z).trace := trace_blockLift hs Y Z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, h3]
  · rw [hform]
    exact add_nonneg (h0 Y) (mul_nonneg hε (Rqc.hsRe_self_nonneg Y))

omit [DecidableEq α] in
theorem hsN_listComp_allOv_le {ε : Finset (Fin n) → ℝ} (hε : ∀ g, 0 ≤ ε g) (hε1 : ∀ g, ε g ≤ 1)
    (l : List (Finset (Fin n))) (X : MatA) :
    hsN (Rqc.listComp (fun g => allOv t α g + (ε g : ℂ) • LinearMap.id) l X) ≤
      (((t : ℝ) ^ 2 + 1) ^ 2) ^ l.length * hsN X := by
  induction l with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul]
    exact le_rfl
  | cons g l ih =>
    rw [Rqc.listComp_cons, List.length_cons, pow_succ', mul_assoc]
    exact (hsN_allOv_add_le g (hε g) (hε1 g) _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Region

/-! ## The average over a region in the first copy -/

/-- **The average over the region `g` in the first copy** is the contraction of the first row copy with the first
column copy. -/
theorem pullMap_firstCopy_eq_pairOv [Fintype α] [DecidableEq α] (g : Finset (Fin n)) :
    Rqc.pullMap (firstCopyEquiv t α) (regionCE (q := q) 1 0 ((Fin t → Reg n q) × α) g) = pairOv (t + 1) α g 0 := by
  rw [pullMap_regionCE_eq_regionTwirl]
  obtain ⟨f, hf⟩ : ∃ f, f = firstCopyE (regionCopiesEquiv (q := q) α (t + 1) g) := ⟨_, rfl⟩
  rw [← hf]
  -- the first copy with the configuration `c` on `g`
  have hset : ∀ (x : PReg n q (t + 1) 0 × α) (c : ↥g → Fin q), f.symm (fun _ => c, (f x).2) =
      ((setRegion (regionSplit g) x.1.1 0 c, Fin.elim0), x.2) := fun x c => by
    rw [Equiv.symm_apply_eq, hf]
    refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun m => ?_) rfl))
    · change c = restrictB g (setRegion (regionSplit g) x.1.1 0 c 0)
      rw [setRegion_self, restrictB_regionSplit_symm]
    · change restrictB g (x.1.1 j.succ) = restrictB g (setRegion (regionSplit g) x.1.1 0 c j.succ)
      rw [setRegion_of_ne _ _ (Fin.succ_ne_zero j)]
    · change restrictB gᶜ (x.1.1 m) = restrictB gᶜ (setRegion (regionSplit g) x.1.1 0 c m)
      by_cases hm : m = 0
      · subst hm
        rw [setRegion_self, restrictB_compl_regionSplit_symm]
        rfl
      · rw [setRegion_of_ne _ _ hm]
  refine LinearMap.ext fun X => Matrix.ext fun x y => ?_
  have h1 := regionTwirl_one_apply f X (f x).1 (f y).1 (f x).2 (f y).2
  rw [Prod.mk.eta, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  have h2 : pairOv (t + 1) α g 0 X x y =
      if (regionSplit g (x.1.1 0)).1 = (regionSplit g (y.1.1 0)).1 then
        (Fintype.card (↥g → Fin q) : ℂ)⁻¹ * ∑ c, X ((setRegion (regionSplit g) x.1.1 0 c, Fin.elim0), x.2)
          ((setRegion (regionSplit g) y.1.1 0 c, Fin.elim0), y.2) else 0 :=
    regionPairProj_apply (regionSplit g) 0 0 (copiesBlock (t + 1) x.2 y.2 X) x.1.1 y.1.1
  have h3 : (f x).1 0 = (regionSplit g (x.1.1 0)).1 := by rw [hf]; rfl
  have h4 : (f y).1 0 = (regionSplit g (y.1.1 0)).1 := by rw [hf]; rfl
  rw [h1, h2, h3, h4]
  simp only [hset]
  split_ifs
  · rw [mul_one, div_eq_mul_inv, mul_comm]
  · rw [mul_zero]

end StrongKDesign

end
