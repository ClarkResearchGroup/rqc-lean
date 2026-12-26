import Designs.KCopies.Averages.RegionSplit
import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.Weak.Relative.HigherMoments.Merging.InitialCost
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls
import RqcLean.Channel.PullTwirl
import RqcLean.Haar.Weingarten.FirstCopyTwirl
import RqcLean.Matrix.PartialTrace

/-!
# From `t + 1` copies to `t` copies

The twirl of the first of `t + 1` copies turns a matrix on `t + 1` copies with reference `α` into a matrix on `t` copies
with the reference `Reg n q × α`. This file compares the squared norms after the twirls of the blocks of a partition
before and after this step.

## Main results

* `dropCopy t α`: twirl the first copy, and count it as part of the reference.
* `dropCopy_groupTwirl`: `dropCopy` intertwines every twirl by `U^{⊗(t+1)} ⊗ 1` with the same twirl on `t` copies.
* `partCE_one_copy`: on one copy the product of the twirls of the blocks of a partition is the global twirl.
* **`hsN_partCE_succ_le`**: `‖E_P Z‖² ≤ (t+1)^(2 · blocks) ‖E_P (dropCopy Z)‖²` for `Z ⪰ 0`, with `t + 1` copies on
  the left and `t` copies on the right. The constant does not depend on `q` or on the sizes of the blocks.
* `hsN_haarCE_dropCopy_le`: the squared norm after the global twirl does not increase under `dropCopy`.

**Proof idea.** The matrix `U^{⊗(t+1)} ⊗ 1` is the product of `U` on the first copy (`firstRep`) and of `U^{⊗t}` on
the other copies (`restRep`), and these two commute. The twirl of the first copy absorbs the first factor, and the
second factor can be pulled out of it. This gives `dropCopy_groupTwirl`.

For the norm bound let `Y = E_P Z`. For a block `A` the matrix `Y` commutes with all `u^{⊗(t+1)}` on `A`, so it is at
most `(t+1)²` times its twirl over the block `A` of the first copy (`posSemidef_sq_smul_firstCopyTwirl_sub`). The result
still commutes with all `u^{⊗(t+1)}` on the other blocks, so the bound can be applied to one block after the other. A
matrix on one copy (without reference) that commutes with all unitaries on the blocks is a multiple of the identity, so
the product of the block twirls of the first copy is the full twirl `D` of the first copy. Hence
`Y ≤ (t+1)^(2 · blocks) D Y`. The trace against `Y ⪰ 0` gives `‖Y‖² ≤ (t+1)^(2 · blocks) ‖D Y‖²`, and `D Y` is
`dropCopy Y = E_P (dropCopy Z)` up to the order of the tensor factors.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Decompositions of the register -/

/-- A family is given by its first entry and the other entries. -/
theorem cons_zero_succ {β : Type*} {m : ℕ} (f : Fin (m + 1) → β) :
    (Fin.cons (f 0) (fun j => f j.succ) : Fin (m + 1) → β) = f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
  · rw [Fin.cons_succ]

variable {n q : ℕ} (t : ℕ) (α : Type*)

/-- The first copy as the only copy, and the other `t` copies as part of the reference. -/
def firstCopyEquiv : PReg n q (t + 1) 0 × α ≃ PReg n q 1 0 × ((Fin t → Reg n q) × α) where
  toFun x := ((fun _ => x.1.1 0, Fin.elim0), (fun j => x.1.1 j.succ, x.2))
  invFun y := ((Fin.cons (y.1.1 0) y.2.1, Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (cons_zero_succ x.1.1) (Subsingleton.elim _ _)) rfl
  right_inv y := by
    obtain ⟨⟨a, b⟩, c, r⟩ := y
    refine Prod.ext (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)) (Prod.ext (funext fun j => ?_) rfl)
    · show (Fin.cons (a 0) c : Fin (t + 1) → Reg n q) 0 = a i
      rw [Fin.cons_zero, Subsingleton.elim i 0]
    · show (Fin.cons (a 0) c : Fin (t + 1) → Reg n q) j.succ = c j
      rw [Fin.cons_succ]

/-- The last `t` copies as the copies, and the first copy as part of the reference. -/
def restCopyEquiv : PReg n q (t + 1) 0 × α ≃ PReg n q t 0 × (Reg n q × α) where
  toFun x := ((fun j => x.1.1 j.succ, Fin.elim0), (x.1.1 0, x.2))
  invFun y := ((Fin.cons y.2.1 y.1.1, Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (cons_zero_succ x.1.1) (Subsingleton.elim _ _)) rfl
  right_inv y := by
    obtain ⟨⟨a, b⟩, c, r⟩ := y
    refine Prod.ext (Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _)) (Prod.ext ?_ rfl)
    · show (Fin.cons c a : Fin (t + 1) → Reg n q) j.succ = a j
      rw [Fin.cons_succ]
    · show (Fin.cons c a : Fin (t + 1) → Reg n q) 0 = c
      rw [Fin.cons_zero]

/-- The first copy as the first factor, and the other copies with the reference as the second factor. -/
def copyHeadEquiv : PReg n q (t + 1) 0 × α ≃ Reg n q × ((Fin t → Reg n q) × α) where
  toFun x := (x.1.1 0, (fun j => x.1.1 j.succ, x.2))
  invFun y := ((Fin.cons y.1 y.2.1, Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (cons_zero_succ x.1.1) (Subsingleton.elim _ _)) rfl
  right_inv y := by
    obtain ⟨a, c, r⟩ := y
    refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
    · show (Fin.cons a c : Fin (t + 1) → Reg n q) 0 = a
      rw [Fin.cons_zero]
    · show (Fin.cons a c : Fin (t + 1) → Reg n q) j.succ = c j
      rw [Fin.cons_succ]

/-- One copy without the empty family of conjugate copies. -/
def oneCopyEquiv (β : Type*) : PReg n q 1 0 × β ≃ Reg n q × β where
  toFun x := (x.1.1 0, x.2)
  invFun y := ((fun _ => y.1, Fin.elim0), y.2)
  left_inv x := Prod.ext (Prod.ext (funext fun i => congrArg x.1.1 (Subsingleton.elim 0 i)) (Subsingleton.elim _ _)) rfl
  right_inv _ := rfl

/-- The sites of `A` in each of the `r` copies as the copies, and all other sites as part of the reference. -/
def regionCopiesEquiv (r : ℕ) (A : Finset (Fin n)) :
    PReg n q r 0 × α ≃ (Fin r → (↥A → Fin q)) × ((Fin r → (↥Aᶜ → Fin q)) × α) where
  toFun x := (fun m => restrictB A (x.1.1 m), (fun m => restrictB Aᶜ (x.1.1 m), x.2))
  invFun y := ((fun m => (regionSplit A).symm (y.1 m, y.2.1 m), Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (funext fun m => regionSplit_symm_restrictB A (x.1.1 m)) (Subsingleton.elim _ _)) rfl
  right_inv y := Prod.ext (funext fun m => restrictB_regionSplit_symm A (y.1 m, y.2.1 m))
    (Prod.ext (funext fun m => restrictB_compl_regionSplit_symm A (y.1 m, y.2.1 m)) rfl)

/-- Two configurations have the same reference part for `regionCopiesEquiv` if they agree off `A` in every copy and have
the same reference. -/
theorem regionCopiesEquiv_snd_iff (r : ℕ) (A : Finset (Fin n)) (x y : PReg n q r 0 × α) :
    (regionCopiesEquiv α r A x).2 = (regionCopiesEquiv α r A y).2 ↔
      (∀ m, AgreeOff A (x.1.1 m) (y.1.1 m)) ∧ x.2 = y.2 := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact ⟨fun m => agreeOff_iff_compl.2 (congrFun h1 m), h2⟩
  · rintro ⟨hA, hr⟩
    exact Prod.ext (funext fun m => agreeOff_iff_compl.1 (hA m)) hr

/-! ## General facts on norms and twirls -/

/-- Relabelling the basis does not change the squared norm. -/
theorem hsN_submatrix_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (X : Matrix ι ι ℂ) :
    hsN (X.submatrix e e) = hsN X := by
  unfold hsN
  rw [conjTranspose_submatrix, Rqc.submatrix_mul_submatrix_equiv, Rqc.trace_submatrix_equiv]

/-- A Haar twirl does not change if its argument is first conjugated by an element of the representation. -/
theorem haarTwirl_conj {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (π : UG κ →ₜ* unitaryGroup ι ℂ) (U : UG κ) (X : Matrix ι ι ℂ) :
    Rqc.groupTwirl (haar κ) π ((π U : Matrix ι ι ℂ) * X * (π U : Matrix ι ι ℂ)ᴴ) = Rqc.groupTwirl (haar κ) π X := by
  have hc : ∀ Y : Matrix ι ι ℂ, Rqc.groupTwirl (haar κ) π Y = Y → Commute (π U : Matrix ι ι ℂ) Y :=
    fun Y hY => (Rqc.groupTwirl_eq_self_iff (haar κ)).1 hY U
  rw [Matrix.mul_assoc, (Rqc.isCondExp_groupTwirl (haar κ) π).map_mul_comm hc (X * (π U : Matrix ι ι ℂ)ᴴ),
    Matrix.mul_assoc, Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (π U).2, Matrix.mul_one]

/-- The entries of `U^{⊗p} ⊗ 1`. -/
theorem parRepA_zero_apply {β : Type*} [Fintype β] [DecidableEq β] (p : ℕ) (U : UG (Reg n q))
    (x y : PReg n q p 0 × β) :
    (parRepA p 0 β U : Matrix (PReg n q p 0 × β) (PReg n q p 0 × β) ℂ) x y =
      (∏ i, (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 i) (y.1.1 i)) * (1 : Matrix β β ℂ) x.2 y.2 := by
  rw [coe_parRepA, Matrix.kroneckerMap_apply]
  simp [parRep]

variable [Fintype α] [DecidableEq α]

local notation "MatI" => Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ
local notation "MatT" => Matrix (PReg n q t 0 × (Reg n q × α)) (PReg n q t 0 × (Reg n q × α)) ℂ
local notation "RefF" => ((Fin t → Reg n q) × α)

/-! ## The factors of `U^{⊗(t+1)}` -/

/-- `U` on the first of `t + 1` copies. -/
def firstRep : UG (Reg n q) →ₜ* unitaryGroup (PReg n q (t + 1) 0 × α) ℂ :=
  Rqc.pullRep (firstCopyEquiv t α) (parRepA 1 0 RefF)

/-- `U^{⊗t}` on the last `t` of `t + 1` copies. -/
def restRep : UG (Reg n q) →ₜ* unitaryGroup (PReg n q (t + 1) 0 × α) ℂ :=
  Rqc.pullRep (restCopyEquiv t α) (parRepA t 0 (Reg n q × α))

theorem coe_firstRep (U : UG (Reg n q)) :
    (firstRep t α U : MatI) = ((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix RefF RefF ℂ)).submatrix
      (copyHeadEquiv t α) (copyHeadEquiv t α) := by
  ext x y
  have h := parRepA_zero_apply 1 U (firstCopyEquiv t α x) (firstCopyEquiv t α y)
  rw [Fin.prod_univ_one] at h
  exact h

theorem coe_restRep (U : UG (Reg n q)) :
    (restRep t α U : MatI) = ((1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
      (Rqc.tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))).submatrix
        (copyHeadEquiv t α) (copyHeadEquiv t α) := by
  ext x y
  have h1 : (1 : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) = 1 := Matrix.one_kronecker_one
  have h2 : (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) (x.1.1 0, x.2) (y.1.1 0, y.2) =
      (1 : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 0) (y.1.1 0) * (1 : Matrix α α ℂ) x.2 y.2 :=
    (congrFun (congrFun h1 (x.1.1 0, x.2)) (y.1.1 0, y.2)).symm
  refine (parRepA_zero_apply t U (restCopyEquiv t α x) (restCopyEquiv t α y)).trans ?_
  show (∏ j : Fin t, (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 j.succ) (y.1.1 j.succ)) *
      (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) (x.1.1 0, x.2) (y.1.1 0, y.2) =
    (1 : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 0) (y.1.1 0) *
      ((∏ j : Fin t, (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 j.succ) (y.1.1 j.succ)) *
        (1 : Matrix α α ℂ) x.2 y.2)
  rw [h2]
  ring

theorem coe_parRepA_succ (U : UG (Reg n q)) :
    (parRepA (t + 1) 0 α U : MatI) = ((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
      (Rqc.tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))).submatrix
        (copyHeadEquiv t α) (copyHeadEquiv t α) := by
  ext x y
  refine (parRepA_zero_apply (t + 1) U x y).trans ?_
  show _ = (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 0) (y.1.1 0) *
      ((∏ j : Fin t, (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 j.succ) (y.1.1 j.succ)) *
        (1 : Matrix α α ℂ) x.2 y.2)
  rw [Fin.prod_univ_succ, mul_assoc]

theorem firstRep_mul_restRep (U V : UG (Reg n q)) :
    (firstRep t α U : MatI) * (restRep t α V : MatI) = ((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
      (Rqc.tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))).submatrix
        (copyHeadEquiv t α) (copyHeadEquiv t α) := by
  rw [coe_firstRep, coe_restRep, Rqc.submatrix_mul_submatrix_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- A unitary on the first copy commutes with unitaries on the other copies. -/
theorem firstRep_comm_restRep (U V : UG (Reg n q)) :
    (firstRep t α U : MatI) * (restRep t α V : MatI) = (restRep t α V : MatI) * (firstRep t α U : MatI) := by
  rw [firstRep_mul_restRep, coe_firstRep, coe_restRep, Rqc.submatrix_mul_submatrix_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- `U^{⊗(t+1)}` is the product of `U` on the first copy and of `U^{⊗t}` on the other copies. -/
theorem parRepA_succ_eq_mul (U : UG (Reg n q)) :
    (parRepA (t + 1) 0 α U : MatI) = (firstRep t α U : MatI) * (restRep t α U : MatI) := by
  rw [firstRep_mul_restRep, coe_parRepA_succ]

/-- If `U` and `V` commute, then `U^{⊗(t+1)}` commutes with `V` on the first copy. -/
theorem parRepA_succ_comm_firstRep {U V : UG (Reg n q)}
    (h : (U : Matrix (Reg n q) (Reg n q) ℂ) * (V : Matrix (Reg n q) (Reg n q) ℂ) =
      (V : Matrix (Reg n q) (Reg n q) ℂ) * (U : Matrix (Reg n q) (Reg n q) ℂ)) :
    (parRepA (t + 1) 0 α U : MatI) * (firstRep t α V : MatI) =
      (firstRep t α V : MatI) * (parRepA (t + 1) 0 α U : MatI) := by
  rw [coe_parRepA_succ, coe_firstRep, Rqc.submatrix_mul_submatrix_equiv, Rqc.submatrix_mul_submatrix_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h, Matrix.mul_one, Matrix.one_mul]

/-- The twirl of the first copy is the Haar twirl over `firstRep`. -/
theorem pullMap_haarCE_eq :
    Rqc.pullMap (firstCopyEquiv t α) (haarCE (n := n) (q := q) 1 0 RefF) =
      Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) :=
  Rqc.pullMap_groupTwirl _ _ _

/-! ## Removing one copy -/

/-- Twirl the first of `t + 1` copies by a Haar unitary, and count it as part of the reference. -/
def dropCopy : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × (Reg n q × α)) (PReg n q t 0 × (Reg n q × α)) ℂ :=
  Rqc.reindexL (restCopyEquiv t α) ∘ₗ Rqc.pullMap (firstCopyEquiv t α) (haarCE 1 0 ((Fin t → Reg n q) × α))

theorem dropCopy_apply (X : MatI) :
    dropCopy t α X = (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) X).submatrix
      (restCopyEquiv t α).symm (restCopyEquiv t α).symm := by
  rw [← pullMap_haarCE_eq]
  rfl

/-- `dropCopy` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_dropCopy {X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hX : X.PosSemidef) :
    (dropCopy t α X).PosSemidef := by
  rw [dropCopy_apply]
  exact (Rqc.posSemidef_groupTwirl _ _ hX).submatrix _

/-- `dropCopy` intertwines conjugation by `U^{⊗(t+1)} ⊗ 1` and by `U^{⊗t} ⊗ 1`. -/
theorem dropCopy_conj (U : UG (Reg n q)) (X : MatI) :
    dropCopy t α ((parRepA (t + 1) 0 α U : MatI) * X * (parRepA (t + 1) 0 α U : MatI)ᴴ) =
      (parRepA t 0 (Reg n q × α) U : MatT) * dropCopy t α X * (parRepA t 0 (Reg n q × α) U : MatT)ᴴ := by
  have hr : Rqc.InRepCommutant (firstRep t α) (restRep t α U : MatI) := fun V => firstRep_comm_restRep t α V U
  have hr' : Rqc.InRepCommutant (firstRep t α) (restRep t α U : MatI)ᴴ := hr.conjTranspose
  have h1 : Rqc.groupTwirl (haar (Reg n q)) (firstRep t α)
      ((parRepA (t + 1) 0 α U : MatI) * X * (parRepA (t + 1) 0 α U : MatI)ᴴ) =
      (restRep t α U : MatI) * Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) X * (restRep t α U : MatI)ᴴ := by
    have h0 : (parRepA (t + 1) 0 α U : MatI) * X * (parRepA (t + 1) 0 α U : MatI)ᴴ =
        (firstRep t α U : MatI) * ((restRep t α U : MatI) * X * (restRep t α U : MatI)ᴴ) *
          (firstRep t α U : MatI)ᴴ := by
      rw [parRepA_succ_eq_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h0, haarTwirl_conj (firstRep t α) U, Rqc.groupTwirl_mul_right (haar (Reg n q)) hr',
      Rqc.groupTwirl_mul_left (haar (Reg n q)) hr]
  have h2 : (parRepA t 0 (Reg n q × α) U : MatT) =
      (restRep t α U : MatI).submatrix (restCopyEquiv t α).symm (restCopyEquiv t α).symm :=
    (Rqc.submatrix_submatrix_symm (restCopyEquiv t α) (parRepA t 0 (Reg n q × α) U : MatT)).symm
  rw [dropCopy_apply, dropCopy_apply, h1, h2, conjTranspose_submatrix, Rqc.submatrix_mul_submatrix_equiv,
    Rqc.submatrix_mul_submatrix_equiv]

/-- **`dropCopy` intertwines the twirls on `t + 1` and on `t` copies**, for unitaries `φ g` on the register with any
law. -/
theorem dropCopy_groupTwirl {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G →ₜ* UG (Reg n q))
    (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (Rqc.groupTwirl μ ((parRepA (t + 1) 0 α).comp φ) X) =
      Rqc.groupTwirl μ ((parRepA t 0 (Reg n q × α)).comp φ) (dropCopy t α X) :=
  Rqc.map_groupTwirl μ (π := (parRepA (t + 1) 0 α).comp φ) (σ := (parRepA t 0 (Reg n q × α)).comp φ)
    (dropCopy t α) (fun g Y => dropCopy_conj t α (φ g) Y) X

theorem dropCopy_gateCE (e : Edge n) (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (gateCE (t + 1) 0 α e X) = gateCE t 0 (Reg n q × α) e (dropCopy t α X) :=
  dropCopy_groupTwirl t α _ (gateRep e) X

theorem dropCopy_haarCE (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    dropCopy t α (haarCE (t + 1) 0 α X) = haarCE t 0 (Reg n q × α) (dropCopy t α X) :=
  Rqc.map_groupTwirl (haar (Reg n q)) (π := parRepA (t + 1) 0 α) (σ := parRepA t 0 (Reg n q × α))
    (dropCopy t α) (fun U Y => dropCopy_conj t α U Y) X

theorem dropCopy_regionCE (A : Finset (Fin n)) (X : MatI) :
    dropCopy t α (regionCE (t + 1) 0 α A X) = regionCE t 0 (Reg n q × α) A (dropCopy t α X) :=
  dropCopy_groupTwirl t α _ (regionRep A) X

theorem dropCopy_partCE (P : List (Finset (Fin n))) (X : MatI) :
    dropCopy t α (partCE (t + 1) α P X) = partCE t (Reg n q × α) P (dropCopy t α X) := by
  induction P generalizing X with
  | nil => rfl
  | cons A P ih =>
    rw [siteTw_partCE_cons (t + 1) α, ih, dropCopy_regionCE, siteTw_partCE_cons t (Reg n q × α)]

/-- The squared norm after the global twirl does not increase under `dropCopy`. -/
theorem hsN_haarCE_dropCopy_le (X : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ) :
    hsN (haarCE t 0 (Reg n q × α) (dropCopy t α X)) ≤ hsN (haarCE (t + 1) 0 α X) := by
  rw [← dropCopy_haarCE, dropCopy_apply, hsN_submatrix_relabel]
  exact hsN_map_le (Rqc.isCondExp_groupTwirl _ _) _

/-! ## Matrices that commute with all unitaries on the blocks of a partition -/

section Register

theorem embedRegion_mul_apply_extendB (A : Finset (Fin n)) (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)
    (m : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) (a : ↥A → Fin q) :
    (embedRegion A u * m) (extendB A x a) y = ∑ c, u a c * m (extendB A x c) y := by
  refine Eq.trans ?_ (sum_agreeOff A x fun c => u a c * m (extendB A x c) y)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  show embedRegion A u (extendB A x a) z * m z y =
    if AgreeOff A x z then u a (restrictB A z) * m (extendB A x (restrictB A z)) y else 0
  by_cases hz : AgreeOff A x z
  · have hz' : AgreeOff A (extendB A x a) z := (agreeOff_extendB A x a).symm.trans hz
    rw [ite_eq_left hz, extendB_restrictB A hz]
    simp only [embedRegion, Matrix.of_apply, restrictB_extendB]
    rw [ite_eq_left hz']
  · have hz' : ¬ AgreeOff A (extendB A x a) z := fun h => hz ((agreeOff_extendB A x a).trans h)
    rw [ite_eq_right hz]
    simp only [embedRegion, Matrix.of_apply]
    rw [ite_eq_right hz', zero_mul]

theorem mul_embedRegion_apply_extendB (A : Finset (Fin n)) (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)
    (m : Matrix (Reg n q) (Reg n q) ℂ) (x y : Reg n q) (b : ↥A → Fin q) :
    (m * embedRegion A u) x (extendB A y b) = ∑ c, m x (extendB A y c) * u c b := by
  refine Eq.trans ?_ (sum_agreeOff A y fun c => m x (extendB A y c) * u c b)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  show m x z * embedRegion A u z (extendB A y b) =
    if AgreeOff A y z then m x (extendB A y (restrictB A z)) * u (restrictB A z) b else 0
  by_cases hz : AgreeOff A y z
  · have hz' : AgreeOff A z (extendB A y b) := hz.symm.trans (agreeOff_extendB A y b)
    rw [ite_eq_left hz, extendB_restrictB A hz]
    simp only [embedRegion, Matrix.of_apply, restrictB_extendB]
    rw [ite_eq_left hz']
  · have hz' : ¬ AgreeOff A z (extendB A y b) := fun h => hz ((agreeOff_extendB A y b).trans h.symm)
    rw [ite_eq_right hz]
    simp only [embedRegion, Matrix.of_apply]
    rw [ite_eq_right hz', mul_zero]

/-- If `m` commutes with all unitaries on the sites of `A`, then its entries with fixed values off `A` form a multiple
of the identity. -/
theorem exists_scalar_of_comm_region (A : Finset (Fin n)) (m : Matrix (Reg n q) (Reg n q) ℂ)
    (h : ∀ u : UG (↥A → Fin q), embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) * m =
      m * embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) (x y : Reg n q) :
    ∃ c : ℂ, ∀ a b : ↥A → Fin q, m (extendB A x a) (extendB A y b) = if a = b then c else 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (↥A → Fin q) (↥A → Fin q) ℂ,
      ∀ a b, N a b = m (extendB A x a) (extendB A y b) :=
    ⟨Matrix.of fun a b => m (extendB A x a) (extendB A y b), fun _ _ => rfl⟩
  have hcomm : ∀ u : UG (↥A → Fin q), (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) * N =
      N * (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) := fun u => by
    ext a b
    have h1 := congrFun (congrFun (h u) (extendB A x a)) (extendB A y b)
    rw [embedRegion_mul_apply_extendB, mul_embedRegion_apply_extendB] at h1
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hN]
    exact h1
  have hscal : N = (N.trace / (Fintype.card (↥A → Fin q) : ℂ)) • (1 : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) :=
    Rqc.eq_smul_one_of_comm_unitaryι N fun u => by
      show (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) * N * (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)ᴴ = N
      rw [hcomm u, Matrix.mul_assoc, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup u.2, Matrix.mul_one]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = N.trace / (Fintype.card (↥A → Fin q) : ℂ) := ⟨_, rfl⟩
  rw [← hc] at hscal
  refine ⟨c, fun a b => ?_⟩
  rw [← hN, congrFun (congrFun hscal a) b, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- **A matrix on the register that commutes with all unitaries on each of a family of regions that cover all sites
commutes with every matrix.** -/
theorem mul_comm_of_comm_regions {P : List (Finset (Fin n))} (hP : ∀ x, ∃ A ∈ P, x ∈ A)
    {m : Matrix (Reg n q) (Reg n q) ℂ}
    (h : ∀ A ∈ P, ∀ u : UG (↥A → Fin q), embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) * m =
      m * embedRegion A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    U * m = m * U := by
  -- the entries off the diagonal vanish
  have hoff : ∀ x y : Reg n q, x ≠ y → m x y = 0 := by
    intro x y hxy
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hxy
    obtain ⟨A, hA, hkA⟩ := hP k
    obtain ⟨c, hc⟩ := exists_scalar_of_comm_region A m (h A hA) x y
    have hne : ¬ restrictB A x = restrictB A y := fun h' => hk (congrFun h' ⟨k, hkA⟩)
    have h1 := hc (restrictB A x) (restrictB A y)
    rw [extendB_restrictB A (AgreeOff.refl x), extendB_restrictB A (AgreeOff.refl y), ite_eq_right hne] at h1
    exact h1
  -- a change of the values on one block does not change the diagonal entry
  have hstep : ∀ A ∈ P, ∀ x y : Reg n q, AgreeOff A x y → m x x = m y y := by
    intro A hA x y hxy
    obtain ⟨c, hc⟩ := exists_scalar_of_comm_region A m (h A hA) x x
    have h1 := hc (restrictB A x) (restrictB A x)
    have h2 := hc (restrictB A y) (restrictB A y)
    rw [extendB_restrictB A (AgreeOff.refl x), ite_eq_left rfl] at h1
    rw [extendB_restrictB A hxy, ite_eq_left rfl] at h2
    rw [h1, h2]
  have hdiag : ∀ L : List (Finset (Fin n)), (∀ A ∈ L, A ∈ P) → ∀ x y : Reg n q,
      (∀ k, (∀ A ∈ L, k ∉ A) → x k = y k) → m x x = m y y := by
    intro L
    induction L with
    | nil =>
      intro _ x y hxy
      have hxy' : x = y := funext fun k => hxy k (by simp)
      rw [hxy']
    | cons A L ih =>
      intro hL x y hxy
      have h1 := hstep A (hL A List.mem_cons_self) x (extendB A x (restrictB A y)) (agreeOff_extendB A x _)
      have h2 := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB)) (extendB A x (restrictB A y)) y (by
        intro k hk
        by_cases hkA : k ∈ A
        · simp [extendB, restrictB, hkA]
        · have h3 : extendB A x (restrictB A y) k = x k := by simp [extendB, hkA]
          rw [h3]
          refine hxy k fun B hB => ?_
          rcases List.mem_cons.1 hB with hBA | hB
          · rw [hBA]
            exact hkA
          · exact hk B hB)
      exact h1.trans h2
  ext x y
  have hl : ∑ z, U x z * m z y = U x y * m y y :=
    Finset.sum_eq_single y (fun z _ hz => by rw [hoff z y hz, mul_zero])
      (fun hy => absurd (Finset.mem_univ y) hy)
  have hr : ∑ z, m x z * U z y = m x x * U x y :=
    Finset.sum_eq_single x (fun z _ hz => by rw [hoff x z (Ne.symm hz), zero_mul])
      (fun hx => absurd (Finset.mem_univ x) hx)
  have hd : m x x = m y y := hdiag P (fun _ hA => hA) x y (by
    intro k hk
    obtain ⟨A, hA, hkA⟩ := hP k
    exact absurd hkA (hk A hA))
  rw [Matrix.mul_apply, Matrix.mul_apply, hl, hr, hd, mul_comm]

end Register

/-! ## One copy: the twirls of all blocks give the global twirl -/

section OneCopy

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The block of a matrix on the register with reference `β` for two fixed values of the reference. -/
def refBlock (M : Matrix (Reg n q × β) (Reg n q × β) ℂ) (w w' : β) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => M (x, w) (y, w')

theorem kronecker_one_mul_refBlock (V : Matrix (Reg n q) (Reg n q) ℂ) (M : Matrix (Reg n q × β) (Reg n q × β) ℂ)
    (x y : Reg n q) (w w' : β) :
    ((V ⊗ₖ (1 : Matrix β β ℂ)) * M) (x, w) (y, w') = (V * refBlock M w w') x y := by
  rw [Rqc.kronecker_one_mul_apply, Matrix.mul_apply]
  rfl

theorem mul_kronecker_one_refBlock (V : Matrix (Reg n q) (Reg n q) ℂ) (M : Matrix (Reg n q × β) (Reg n q × β) ℂ)
    (x y : Reg n q) (w w' : β) :
    (M * (V ⊗ₖ (1 : Matrix β β ℂ))) (x, w) (y, w') = (refBlock M w w' * V) x y := by
  rw [Rqc.mul_kronecker_one_apply, Matrix.mul_apply]
  rfl

theorem coe_parRepA_one (U : UG (Reg n q)) :
    (parRepA 1 0 β U : Matrix (PReg n q 1 0 × β) (PReg n q 1 0 × β) ℂ) =
      ((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix β β ℂ)).submatrix (oneCopyEquiv β) (oneCopyEquiv β) := by
  ext x y
  have h := parRepA_zero_apply 1 U x y
  rw [Fin.prod_univ_one] at h
  exact h

/-- A matrix on one copy commutes with `V ⊗ 1` if all its blocks for fixed values of the reference commute with `V`. -/
theorem parRepA_one_comm_iff (V : UG (Reg n q)) (M : Matrix (Reg n q × β) (Reg n q × β) ℂ) :
    ((parRepA 1 0 β V : Matrix (PReg n q 1 0 × β) (PReg n q 1 0 × β) ℂ) *
        M.submatrix (oneCopyEquiv β) (oneCopyEquiv β) =
      M.submatrix (oneCopyEquiv β) (oneCopyEquiv β) *
        (parRepA 1 0 β V : Matrix (PReg n q 1 0 × β) (PReg n q 1 0 × β) ℂ)) ↔
      ∀ w w', (V : Matrix (Reg n q) (Reg n q) ℂ) * refBlock M w w' =
        refBlock M w w' * (V : Matrix (Reg n q) (Reg n q) ℂ) := by
  rw [coe_parRepA_one, Rqc.submatrix_mul_submatrix_equiv, Rqc.submatrix_mul_submatrix_equiv]
  constructor
  · intro h w w'
    ext x y
    have h1 : (((V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * M) (x, w) (y, w') =
        (M * ((V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix β β ℂ))) (x, w) (y, w') :=
      congrFun (congrFun h ((oneCopyEquiv β).symm (x, w))) ((oneCopyEquiv β).symm (y, w'))
    rw [kronecker_one_mul_refBlock, mul_kronecker_one_refBlock] at h1
    exact h1
  · intro h
    have h1 : ((V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * M =
        M * ((V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix β β ℂ)) := by
      ext ⟨x, w⟩ ⟨y, w'⟩
      rw [kronecker_one_mul_refBlock, mul_kronecker_one_refBlock, h w w']
    rw [h1]

/-- A matrix on one copy that commutes with all unitaries on regions that cover all sites commutes with all unitaries on
the copy. -/
theorem inRepCommutant_one_copy {P : List (Finset (Fin n))} (hP : ∀ x, ∃ A ∈ P, x ∈ A)
    {W : Matrix (PReg n q 1 0 × β) (PReg n q 1 0 × β) ℂ}
    (h : ∀ A ∈ P, Rqc.InRepCommutant ((parRepA 1 0 β).comp (regionRep A)) W) :
    Rqc.InRepCommutant (parRepA 1 0 β) W := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Reg n q × β) (Reg n q × β) ℂ,
      W = M.submatrix (oneCopyEquiv β) (oneCopyEquiv β) :=
    ⟨W.submatrix (oneCopyEquiv β).symm (oneCopyEquiv β).symm,
      (Rqc.submatrix_symm_submatrix (oneCopyEquiv β) W).symm⟩
  subst hM
  intro U
  refine (parRepA_one_comm_iff U M).2 fun w w' => ?_
  refine mul_comm_of_comm_regions hP (fun A hA u => ?_) _
  exact (parRepA_one_comm_iff (regionRep A u) M).1 (h A hA u) w w'

end OneCopy

/-- The global twirl absorbs the twirls of all blocks. -/
theorem haarCE_partCE (P : List (Finset (Fin n))) (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    haarCE t 0 α (partCE t α P X) = haarCE t 0 α X := by
  induction P generalizing X with
  | nil => rfl
  | cons A P ih => rw [siteTw_partCE_cons, ih, haarCE_regionCE]

/-- **On one copy the product of the twirls of the blocks of a partition is the global twirl.** -/
theorem partCE_one_copy {P : List (Finset (Fin n))} (hP : ValidP P)
    (X : Matrix (PReg n q 1 0 × α) (PReg n q 1 0 × α) ℂ) : partCE 1 α P X = haarCE 1 0 α X := by
  have h1 : haarCE 1 0 α (partCE 1 α P X) = partCE 1 α P X := by
    refine Rqc.groupTwirl_of_inRepCommutant _ (inRepCommutant_one_copy hP.2 fun A hA => ?_)
    exact (Rqc.groupTwirl_eq_self_iff (haar (↥A → Fin q))).1 (regionCE_partCE 1 α hP.1 hA (Finset.Subset.refl A) X)
  exact h1.symm.trans (haarCE_partCE 1 α P X)

/-! ## The bound for one block -/

/-- `u^{⊗r}` on the sites of `A` in the two notations. -/
theorem coe_regionRep_regionCopiesEquiv (r : ℕ) (A : Finset (Fin n)) (u : UG (↥A → Fin q)) :
    (Rqc.Weingarten.regionRep (↥A → Fin q) r (regionCopiesEquiv α r A) u :
        Matrix (PReg n q r 0 × α) (PReg n q r 0 × α) ℂ) =
      ((parRepA r 0 α).comp (regionRep A) u : Matrix (PReg n q r 0 × α) (PReg n q r 0 × α) ℂ) := by
  have hsnd : ∀ x y : PReg n q r 0 × α, x.2 = y.2 ↔ (glueGP α r x).2 = (glueGP α r y).2 := by
    intro x y
    refine ⟨fun h => Prod.ext (Subsingleton.elim _ _) h, fun h => ?_⟩
    have h' := congrArg Prod.snd h
    exact h'
  have h1 := regionMat_reindex_eq_glueCopyMat (glueGP α r) A (Equiv.refl (↥A → Fin q)) (regionCopiesEquiv α r A)
    (fun _ _ => rfl) (fun x y => (regionCopiesEquiv_snd_iff α r A x y).trans (and_congr Iff.rfl (hsnd x y)))
    (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)
  have h0 : Matrix.reindex (Equiv.refl (↥A → Fin q)) (Equiv.refl (↥A → Fin q))
      (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) = (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) := by
    ext a b
    rfl
  rw [h0] at h1
  have h2 := parRep_kron_eq_glueCopyMat (α := α) r A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)
  exact h1.trans h2.symm

/-- The twirl of the sites of `A` in the first copy in the two notations. -/
theorem pullMap_regionCE_eq_regionTwirl (A : Finset (Fin n)) :
    Rqc.pullMap (firstCopyEquiv t α) (regionCE (q := q) 1 0 RefF A) =
      Rqc.Weingarten.regionTwirl (↥A → Fin q) 1
        (Rqc.Weingarten.firstCopyE (regionCopiesEquiv α (t + 1) A)) := by
  have hD : Rqc.pullMap (firstCopyEquiv t α) (regionCE (q := q) 1 0 RefF A) =
      Rqc.groupTwirl (haar (↥A → Fin q))
        (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A))) :=
    Rqc.pullMap_groupTwirl _ _ _
  have hπ : ∀ u : UG (↥A → Fin q),
      (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A)) u : MatI) =
        glueCopyMat ((firstCopyEquiv t α).trans (glueGP RefF 1)) A
          (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) := by
    intro u
    ext x y
    have h := congrFun (congrFun (parRep_kron_eq_glueCopyMat (α := RefF) 1 A
      (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) (firstCopyEquiv t α x)) (firstCopyEquiv t α y)
    exact h
  rw [hD]
  refine groupTwirl_eq_regionTwirl_of_copyRange ((firstCopyEquiv t α).trans (glueGP RefF 1)) A
    (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A)))
    ⟨fun u => ⟨u, hπ u⟩, fun u => ⟨u, hπ u⟩⟩ (Equiv.refl (↥A → Fin q))
    (Rqc.Weingarten.firstCopyE (regionCopiesEquiv α (t + 1) A)) (fun _ _ => rfl) fun x y => ?_
  show ((fun j : Fin t => restrictB A (x.1.1 j.succ)),
        ((fun m : Fin (t + 1) => restrictB Aᶜ (x.1.1 m)), x.2)) =
      ((fun j : Fin t => restrictB A (y.1.1 j.succ)),
        ((fun m : Fin (t + 1) => restrictB Aᶜ (y.1.1 m)), y.2)) ↔
    (∀ _ : Fin 1, AgreeOff A (x.1.1 0) (y.1.1 0)) ∧
      ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin t => x.1.1 j.succ), x.2)) =
        ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin t => y.1.1 j.succ), y.2))
  simp only [Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨hA, hc, hr⟩
    refine ⟨fun _ => agreeOff_iff_compl.2 (congrFun hc 0), funext fun j => ?_, hr⟩
    exact (eq_iff_agreeOff_restrictB A).2 ⟨agreeOff_iff_compl.2 (congrFun hc j.succ), congrFun hA j⟩
  · rintro ⟨h0, hj, hr⟩
    refine ⟨funext fun j => congrArg (restrictB A) (congrFun hj j), funext fun m => ?_, hr⟩
    refine Fin.cases ?_ (fun j => ?_) m
    · exact agreeOff_iff_compl.1 (h0 0)
    · exact congrArg (restrictB Aᶜ) (congrFun hj j)

/-- **One block.** If `Y ⪰ 0` is fixed by the twirl of the sites of `A` in all `t + 1` copies, then `Y` is at most
`(t+1)²` times its twirl over the sites of `A` in the first copy. -/
theorem posSemidef_firstCopy_region_sub (A : Finset (Fin n)) {Y : MatI} (hY : Y.PosSemidef)
    (hfix : regionCE (t + 1) 0 α A Y = Y) :
    ((((t + 1 : ℕ) : ℝ) ^ 2) • Rqc.pullMap (firstCopyEquiv t α) (regionCE 1 0 RefF A) Y - Y).PosSemidef := by
  rw [pullMap_regionCE_eq_regionTwirl]
  refine Rqc.Weingarten.posSemidef_sq_smul_firstCopyTwirl_sub (regionCopiesEquiv α (t + 1) A) hY fun u => ?_
  rw [coe_regionRep_regionCopiesEquiv]
  exact (Rqc.groupTwirl_eq_self_iff (haar (↥A → Fin q))).1 hfix u

/-- The twirl of `A` in the first copy preserves the matrices that are fixed by the twirl of a disjoint region `B` in
all copies. -/
theorem regionCE_firstCopy_region_fix {A B : Finset (Fin n)} (hAB : Disjoint A B) {Y : MatI}
    (hY : regionCE (t + 1) 0 α B Y = Y) :
    regionCE (t + 1) 0 α B (Rqc.pullMap (firstCopyEquiv t α) (regionCE 1 0 RefF A) Y) =
      Rqc.pullMap (firstCopyEquiv t α) (regionCE 1 0 RefF A) Y := by
  have hD : Rqc.pullMap (firstCopyEquiv t α) (regionCE (q := q) 1 0 RefF A) =
      Rqc.groupTwirl (haar (↥A → Fin q))
        (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A))) :=
    Rqc.pullMap_groupTwirl _ _ _
  have hc : ∀ (u : UG (↥B → Fin q)) (v : UG (↥A → Fin q)),
      ((parRepA (t + 1) 0 α).comp (regionRep B) u : MatI) *
          (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A)) v : MatI) =
        (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A)) v : MatI) *
          ((parRepA (t + 1) 0 α).comp (regionRep B) u : MatI) := by
    intro u v
    have hv : (Rqc.pullRep (firstCopyEquiv t α) ((parRepA 1 0 RefF).comp (regionRep A)) v : MatI) =
        (firstRep t α (regionRep A v) : MatI) := rfl
    have hu : ((parRepA (t + 1) 0 α).comp (regionRep B) u : MatI) =
        (parRepA (t + 1) 0 α (regionRep B u) : MatI) := rfl
    rw [hv, hu]
    exact parRepA_succ_comm_firstRep t α (U := regionRep B u) (V := regionRep A v)
      (embedRegion_comm_of_disjoint hAB.symm (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)
        (v : Matrix (↥A → Fin q) (↥A → Fin q) ℂ))
  have h : regionCE (t + 1) 0 α B (Rqc.pullMap (firstCopyEquiv t α) (regionCE 1 0 RefF A) Y) =
      Rqc.pullMap (firstCopyEquiv t α) (regionCE 1 0 RefF A) (regionCE (t + 1) 0 α B Y) := by
    rw [hD]
    exact Rqc.groupTwirl_comm_of_commute (haar (↥B → Fin q)) (haar (↥A → Fin q)) hc Y
  rw [h, hY]

/-! ## The bound for all blocks -/

/-- **All blocks.** If `Y ⪰ 0` is fixed by the twirls of the disjoint blocks of `L` in all `t + 1` copies, then `Y` is
at most `(t+1)^(2 · blocks)` times its image under the twirls of the blocks in the first copy. -/
theorem posSemidef_firstCopy_part_sub {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) {Y : MatI}
    (hY : Y.PosSemidef) (hfix : ∀ A ∈ L, regionCE (t + 1) 0 α A Y = Y) :
    (((((t + 1 : ℕ) : ℝ) ^ 2) ^ nBlocks L) • Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF L) Y -
      Y).PosSemidef := by
  induction L generalizing Y with
  | nil =>
    have h1 : Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF []) Y = Y :=
      Rqc.submatrix_symm_submatrix (firstCopyEquiv t α) Y
    have h2 : nBlocks ([] : List (Finset (Fin n))) = 0 := by simp [nBlocks]
    rw [h1, h2, pow_zero, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  | cons A L ih =>
    obtain ⟨hA, hL'⟩ := List.pairwise_cons.1 hL
    obtain ⟨Y', hY'⟩ : ∃ Y' : MatI, Y' = Rqc.pullMap (firstCopyEquiv t α) (regionCE 1 0 RefF A) Y := ⟨_, rfl⟩
    have hpull : Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF (A :: L)) Y =
        Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF L) Y' := by
      rw [hY']
      exact LinearMap.congr_fun (Rqc.pullMap_comp (firstCopyEquiv t α) (partCE 1 RefF L) (regionCE 1 0 RefF A)) Y
    have hpsd : Y'.PosSemidef := by
      rw [hY']
      exact ((isCondExp_regionCE (q := q) 1 0 RefF A).pullMap (firstCopyEquiv t α)).posSemidef Y hY
    have hfix' : ∀ B ∈ L, regionCE (t + 1) 0 α B Y' = Y' := fun B hB => by
      rw [hY']
      exact regionCE_firstCopy_region_fix t α (hA B hB) (hfix B (List.mem_cons_of_mem _ hB))
    have h1 := ih hL' hpsd hfix'
    rw [hpull, nBlocks_cons]
    by_cases h0 : A = ∅
    · have hYY : Y' = Y := by
        rw [hY', h0, regionCE_empty]
        exact Rqc.submatrix_symm_submatrix (firstCopyEquiv t α) Y
      rw [ite_eq_left h0, add_zero]
      rw [hYY] at h1 ⊢
      exact h1
    · have h2 := posSemidef_firstCopy_region_sub t α A hY (hfix A List.mem_cons_self)
      rw [← hY'] at h2
      have h3 := (h1.smul (sq_nonneg ((t + 1 : ℕ) : ℝ))).add h2
      rw [smul_sub, smul_smul, ← pow_succ', sub_add_sub_cancel] at h3
      rw [ite_eq_right h0]
      exact h3

/-- **One copy less costs a factor `(t+1)²` per block.** For a partition `P` of the sites and `Z ⪰ 0` on `t + 1` copies,
the squared norm after the twirls of the blocks is at most `(t+1)^(2 · blocks)` times the same quantity for `dropCopy Z`
on `t` copies. -/
theorem hsN_partCE_succ_le {P : List (Finset (Fin n))} (hP : ValidP P)
    {Z : Matrix (PReg n q (t + 1) 0 × α) (PReg n q (t + 1) 0 × α) ℂ} (hZ : Z.PosSemidef) :
    hsN (partCE (t + 1) α P Z) ≤
      ((t + 1 : ℕ) : ℝ) ^ (2 * nBlocks P) * hsN (partCE t (Reg n q × α) P (dropCopy t α Z)) := by
  have hY : (partCE (t + 1) α P Z).PosSemidef := (isCondExp_partCE (t + 1) α hP.1).posSemidef Z hZ
  have hfix : ∀ A ∈ P, regionCE (t + 1) 0 α A (partCE (t + 1) α P Z) = partCE (t + 1) α P Z :=
    fun A hA => regionCE_partCE (t + 1) α hP.1 hA (Finset.Subset.refl A) Z
  have hdrop := dropCopy_partCE t α P Z
  obtain ⟨Y, hYdef⟩ : ∃ Y : MatI, Y = partCE (t + 1) α P Z := ⟨_, rfl⟩
  rw [← hYdef] at hY hfix hdrop ⊢
  -- `Y ≤ (t+1)^(2 · blocks) D Y` for the twirl `D` of the first copy
  have hD : Rqc.pullMap (firstCopyEquiv t α) (partCE 1 RefF P) Y =
      Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y := by
    rw [← pullMap_haarCE_eq, Rqc.pullMap_apply, Rqc.pullMap_apply, partCE_one_copy RefF hP]
  have h1 := posSemidef_firstCopy_part_sub t α hP.1 hY hfix
  rw [hD] at h1
  have hE : Rqc.IsCondExp (Rqc.groupTwirl (haar (Reg n q)) (firstRep (n := n) (q := q) t α)) :=
    Rqc.isCondExp_groupTwirl _ _
  -- pair with `Y`
  have h2 := Rqc.re_trace_mul_nonneg hY h1
  rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, Complex.sub_re, Complex.real_smul,
    Complex.re_ofReal_mul] at h2
  have h3 : hsN Y = (Y * Y).trace.re := by
    unfold hsN
    rw [hY.1.eq]
  have h4 : hsN (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y) =
      (Y * Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y).trace.re := by
    have h : hsN (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y) = Rqc.hsRe Y
        (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y)) :=
      Rqc.hsRe_condExp hE Y (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y)
    rw [h, hE.idem, Rqc.hsRe, hY.1.eq]
  have h5 : hsN (partCE t (Reg n q × α) P (dropCopy t α Z)) =
      hsN (Rqc.groupTwirl (haar (Reg n q)) (firstRep t α) Y) := by
    rw [← hdrop, dropCopy_apply, hsN_submatrix_relabel]
  rw [h5, h4, h3, pow_mul]
  exact sub_nonneg.1 h2

end StrongKDesign

end
