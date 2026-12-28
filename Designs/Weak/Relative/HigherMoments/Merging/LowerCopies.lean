import Designs.Weak.Relative.HigherMoments.Merging.LowerCopy
import RqcLean.Haar.Weingarten.SplitCopies

/-!
# From `h + t` copies to `t` copies

The twirl of the first `h` of `h + t` copies by one Haar unitary turns a matrix on `h + t` copies with reference `α` into
a matrix on `t` copies with the reference `(Fin h → Reg n q) × α`. This file compares the squared norms after the twirls
of the blocks of a partition before and after this step, for a partition with one large block.

## Main results

* `dropCopies h t α`: twirl the first `h` copies, and count them as part of the reference.
* `dropCopies_groupTwirl`: `dropCopies` intertwines every twirl by `U^{⊗(h+t)} ⊗ 1` with the same twirl on `t` copies.
* `hsN_haarCE_dropCopies_le`: the squared norm after the global twirl does not increase under `dropCopies`.
* **`hsN_partCE_add_le`**: `‖E_P Z‖² ≤ 6 (h + t choose h) q^(2 h (n - |B|)) ‖E_P (dropCopies Z)‖²` for `Z ⪰ 0`, a partition
  `P` and a block `B` of `P` with `2 (h + t)² ≤ q^|B|`.

**Proof idea.** The twirl of the sites of `B` in all copies is at most `3 (h + t choose h)` times the same twirl with
independent unitaries on the first `h` and on the last `t` copies (`Rqc.Weingarten.regionTwirl_cpLe_split`), and on the
first `h` copies it is at most `2 q^(2 h (n - |B|))` times the global twirl (`Rqc.Weingarten.regionTwirl_cpLe_extend`).
Both are inequalities in completely positive order, so they give an inequality for the squared norms
(`hsN_le_of_cpLe`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc.Weingarten (hdC tlC hdC_append tlC_append append_hdC_tlC headE tailE partE regionTwirl)

/-! ## Decompositions of the register -/

section Decompositions

variable {n q : ℕ} (h t : ℕ) (α : Type*)

/-- The first `h` copies as the copies, and the last `t` copies as part of the reference. -/
def headCopiesEquiv : PReg n q (h + t) 0 × α ≃ PReg n q h 0 × ((Fin t → Reg n q) × α) where
  toFun x := ((hdC x.1.1, Fin.elim0), (tlC x.1.1, x.2))
  invFun y := ((Fin.append y.1.1 y.2.1, Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (append_hdC_tlC x.1.1) (Subsingleton.elim _ _)) rfl
  right_inv y := Prod.ext (Prod.ext (hdC_append y.1.1 y.2.1) (Subsingleton.elim _ _))
    (Prod.ext (tlC_append y.1.1 y.2.1) rfl)

/-- The last `t` copies as the copies, and the first `h` copies as part of the reference. -/
def tailCopiesEquiv : PReg n q (h + t) 0 × α ≃ PReg n q t 0 × ((Fin h → Reg n q) × α) where
  toFun x := ((tlC x.1.1, Fin.elim0), (hdC x.1.1, x.2))
  invFun y := ((Fin.append y.2.1 y.1.1, Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (append_hdC_tlC x.1.1) (Subsingleton.elim _ _)) rfl
  right_inv y := Prod.ext (Prod.ext (tlC_append y.2.1 y.1.1) (Subsingleton.elim _ _))
    (Prod.ext (hdC_append y.2.1 y.1.1) rfl)

/-- The first `h` copies, the last `t` copies and the reference. -/
def splitCopiesEquiv : PReg n q (h + t) 0 × α ≃ (Fin h → Reg n q) × ((Fin t → Reg n q) × α) where
  toFun x := (hdC x.1.1, (tlC x.1.1, x.2))
  invFun y := ((Fin.append y.1 y.2.1, Fin.elim0), y.2.2)
  left_inv x := Prod.ext (Prod.ext (append_hdC_tlC x.1.1) (Subsingleton.elim _ _)) rfl
  right_inv y := Prod.ext (hdC_append y.1 y.2.1) (Prod.ext (tlC_append y.1 y.2.1) rfl)

end Decompositions

variable {n q : ℕ} (h t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatI" => Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ
local notation "MatT" => Matrix (PReg n q t 0 × ((Fin h → Reg n q) × α)) (PReg n q t 0 × ((Fin h → Reg n q) × α)) ℂ
local notation "RefT" => ((Fin t → Reg n q) × α)
local notation "RefH" => ((Fin h → Reg n q) × α)

/-! ## The factors of `U^{⊗(h+t)}` -/

/-- `U^{⊗h}` on the first `h` of `h + t` copies. -/
def headRep : UG (Reg n q) →ₜ* unitaryGroup (PReg n q (h + t) 0 × α) ℂ :=
  Rqc.pullRep (headCopiesEquiv h t α) (parRepA h 0 RefT)

/-- `U^{⊗t}` on the last `t` of `h + t` copies. -/
def tailRep : UG (Reg n q) →ₜ* unitaryGroup (PReg n q (h + t) 0 × α) ℂ :=
  Rqc.pullRep (tailCopiesEquiv h t α) (parRepA t 0 RefH)

theorem coe_headRep (U : UG (Reg n q)) :
    (headRep h t α U : MatI) = (Rqc.tpowι h (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix RefT RefT ℂ)).submatrix
      (splitCopiesEquiv h t α) (splitCopiesEquiv h t α) := by
  ext x y
  exact parRepA_zero_apply h U (headCopiesEquiv h t α x) (headCopiesEquiv h t α y)

theorem coe_tailRep (U : UG (Reg n q)) :
    (tailRep h t α U : MatI) = ((1 : Matrix (Fin h → Reg n q) (Fin h → Reg n q) ℂ) ⊗ₖ
      (Rqc.tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))).submatrix
        (splitCopiesEquiv h t α) (splitCopiesEquiv h t α) := by
  ext x y
  have h1 : (1 : Matrix (Fin h → Reg n q) (Fin h → Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) = 1 := Matrix.one_kronecker_one
  have h2 : (1 : Matrix RefH RefH ℂ) (hdC x.1.1, x.2) (hdC y.1.1, y.2) =
      (1 : Matrix (Fin h → Reg n q) (Fin h → Reg n q) ℂ) (hdC x.1.1) (hdC y.1.1) * (1 : Matrix α α ℂ) x.2 y.2 :=
    (congrFun (congrFun h1 (hdC x.1.1, x.2)) (hdC y.1.1, y.2)).symm
  refine (parRepA_zero_apply t U (tailCopiesEquiv h t α x) (tailCopiesEquiv h t α y)).trans ?_
  show (∏ j : Fin t, (U : Matrix (Reg n q) (Reg n q) ℂ) (tlC x.1.1 j) (tlC y.1.1 j)) *
      (1 : Matrix RefH RefH ℂ) (hdC x.1.1, x.2) (hdC y.1.1, y.2) =
    (1 : Matrix (Fin h → Reg n q) (Fin h → Reg n q) ℂ) (hdC x.1.1) (hdC y.1.1) *
      ((∏ j : Fin t, (U : Matrix (Reg n q) (Reg n q) ℂ) (tlC x.1.1 j) (tlC y.1.1 j)) * (1 : Matrix α α ℂ) x.2 y.2)
  rw [h2]
  ring

theorem coe_parRepA_add (U : UG (Reg n q)) :
    (parRepA (h + t) 0 α U : MatI) = (Rqc.tpowι h (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
      (Rqc.tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))).submatrix
        (splitCopiesEquiv h t α) (splitCopiesEquiv h t α) := by
  ext x y
  refine (parRepA_zero_apply (h + t) U x y).trans ?_
  show _ = (∏ i : Fin h, (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 (Fin.castAdd t i)) (y.1.1 (Fin.castAdd t i))) *
      ((∏ j : Fin t, (U : Matrix (Reg n q) (Reg n q) ℂ) (x.1.1 (Fin.natAdd h j)) (y.1.1 (Fin.natAdd h j))) *
        (1 : Matrix α α ℂ) x.2 y.2)
  rw [Fin.prod_univ_add, mul_assoc]

theorem headRep_mul_tailRep (U V : UG (Reg n q)) :
    (headRep h t α U : MatI) * (tailRep h t α V : MatI) = (Rqc.tpowι h (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ
      (Rqc.tpowι t (V : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ))).submatrix
        (splitCopiesEquiv h t α) (splitCopiesEquiv h t α) := by
  rw [coe_headRep, coe_tailRep, Rqc.submatrix_mul_submatrix_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- Unitaries on the first `h` copies commute with unitaries on the other copies. -/
theorem headRep_comm_tailRep (U V : UG (Reg n q)) :
    (headRep h t α U : MatI) * (tailRep h t α V : MatI) = (tailRep h t α V : MatI) * (headRep h t α U : MatI) := by
  rw [headRep_mul_tailRep, coe_headRep, coe_tailRep, Rqc.submatrix_mul_submatrix_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- `U^{⊗(h+t)}` is the product of `U^{⊗h}` on the first and of `U^{⊗t}` on the other copies. -/
theorem parRepA_add_eq_mul (U : UG (Reg n q)) :
    (parRepA (h + t) 0 α U : MatI) = (headRep h t α U : MatI) * (tailRep h t α U : MatI) := by
  rw [headRep_mul_tailRep, coe_parRepA_add]

/-- The twirl of the first `h` copies is the Haar twirl over `headRep`. -/
theorem pullMap_head_haarCE_eq :
    Rqc.pullMap (headCopiesEquiv h t α) (haarCE (n := n) (q := q) h 0 RefT) =
      Rqc.groupTwirl (haar (Reg n q)) (headRep h t α) :=
  Rqc.pullMap_groupTwirl _ _ _

/-! ## Removing `h` copies -/

/-- Twirl the first `h` of `h + t` copies by one Haar unitary, and count them as part of the reference. -/
def dropCopies : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q t 0 × ((Fin h → Reg n q) × α)) (PReg n q t 0 × ((Fin h → Reg n q) × α)) ℂ :=
  Rqc.reindexL (tailCopiesEquiv h t α) ∘ₗ Rqc.pullMap (headCopiesEquiv h t α) (haarCE h 0 ((Fin t → Reg n q) × α))

theorem dropCopies_apply (X : MatI) :
    dropCopies h t α X = (Rqc.groupTwirl (haar (Reg n q)) (headRep h t α) X).submatrix
      (tailCopiesEquiv h t α).symm (tailCopiesEquiv h t α).symm := by
  rw [← pullMap_head_haarCE_eq]
  rfl

/-- `dropCopies` maps positive semidefinite matrices to positive semidefinite matrices. -/
theorem posSemidef_dropCopies {X : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ} (hX : X.PosSemidef) :
    (dropCopies h t α X).PosSemidef := by
  rw [dropCopies_apply]
  exact (Rqc.posSemidef_groupTwirl _ _ hX).submatrix _

/-- `dropCopies` intertwines conjugation by `U^{⊗(h+t)} ⊗ 1` and by `U^{⊗t} ⊗ 1`. -/
theorem dropCopies_conj (U : UG (Reg n q)) (X : MatI) :
    dropCopies h t α ((parRepA (h + t) 0 α U : MatI) * X * (parRepA (h + t) 0 α U : MatI)ᴴ) =
      (parRepA t 0 RefH U : MatT) * dropCopies h t α X * (parRepA t 0 RefH U : MatT)ᴴ := by
  have hr : Rqc.InRepCommutant (headRep h t α) (tailRep h t α U : MatI) := fun V => headRep_comm_tailRep h t α V U
  have hr' : Rqc.InRepCommutant (headRep h t α) (tailRep h t α U : MatI)ᴴ := hr.conjTranspose
  have h1 : Rqc.groupTwirl (haar (Reg n q)) (headRep h t α)
      ((parRepA (h + t) 0 α U : MatI) * X * (parRepA (h + t) 0 α U : MatI)ᴴ) =
      (tailRep h t α U : MatI) * Rqc.groupTwirl (haar (Reg n q)) (headRep h t α) X * (tailRep h t α U : MatI)ᴴ := by
    have h0 : (parRepA (h + t) 0 α U : MatI) * X * (parRepA (h + t) 0 α U : MatI)ᴴ =
        (headRep h t α U : MatI) * ((tailRep h t α U : MatI) * X * (tailRep h t α U : MatI)ᴴ) *
          (headRep h t α U : MatI)ᴴ := by
      rw [parRepA_add_eq_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h0, haarTwirl_conj (headRep h t α) U, Rqc.groupTwirl_mul_right (haar (Reg n q)) hr',
      Rqc.groupTwirl_mul_left (haar (Reg n q)) hr]
  have h2 : (parRepA t 0 RefH U : MatT) =
      (tailRep h t α U : MatI).submatrix (tailCopiesEquiv h t α).symm (tailCopiesEquiv h t α).symm :=
    (Rqc.submatrix_submatrix_symm (tailCopiesEquiv h t α) (parRepA t 0 RefH U : MatT)).symm
  rw [dropCopies_apply, dropCopies_apply, h1, h2, conjTranspose_submatrix, Rqc.submatrix_mul_submatrix_equiv,
    Rqc.submatrix_mul_submatrix_equiv]

/-- **`dropCopies` intertwines the twirls on `h + t` and on `t` copies**, for unitaries `φ g` on the register with any
law. -/
theorem dropCopies_groupTwirl {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] (φ : G →ₜ* UG (Reg n q))
    (X : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (Rqc.groupTwirl μ ((parRepA (h + t) 0 α).comp φ) X) =
      Rqc.groupTwirl μ ((parRepA t 0 RefH).comp φ) (dropCopies h t α X) :=
  Rqc.map_groupTwirl μ (π := (parRepA (h + t) 0 α).comp φ) (σ := (parRepA t 0 RefH).comp φ)
    (dropCopies h t α) (fun g Y => dropCopies_conj h t α (φ g) Y) X

theorem dropCopies_gateCE (e : Edge n) (X : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (gateCE (h + t) 0 α e X) = gateCE t 0 ((Fin h → Reg n q) × α) e (dropCopies h t α X) :=
  dropCopies_groupTwirl h t α _ (gateRep e) X

theorem dropCopies_haarCE (X : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    dropCopies h t α (haarCE (h + t) 0 α X) = haarCE t 0 ((Fin h → Reg n q) × α) (dropCopies h t α X) :=
  Rqc.map_groupTwirl (haar (Reg n q)) (π := parRepA (h + t) 0 α) (σ := parRepA t 0 RefH)
    (dropCopies h t α) (fun U Y => dropCopies_conj h t α U Y) X

theorem dropCopies_regionCE (A : Finset (Fin n)) (X : MatI) :
    dropCopies h t α (regionCE (h + t) 0 α A X) = regionCE t 0 RefH A (dropCopies h t α X) :=
  dropCopies_groupTwirl h t α _ (regionRep A) X

theorem dropCopies_partCE (P : List (Finset (Fin n))) (X : MatI) :
    dropCopies h t α (partCE (h + t) α P X) = partCE t RefH P (dropCopies h t α X) := by
  induction P generalizing X with
  | nil => rfl
  | cons A P ih =>
    rw [siteTw_partCE_cons (h + t) α, ih, dropCopies_regionCE, siteTw_partCE_cons t RefH]

/-- The squared norm after the global twirl does not increase under `dropCopies`. -/
theorem hsN_haarCE_dropCopies_le (X : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ) :
    hsN (haarCE t 0 ((Fin h → Reg n q) × α) (dropCopies h t α X)) ≤ hsN (haarCE (h + t) 0 α X) := by
  rw [← dropCopies_haarCE, dropCopies_apply, hsN_submatrix_relabel]
  exact hsN_map_le (Rqc.isCondExp_groupTwirl _ _) _

/-! ## The twirls of a block in the notation of `Rqc.Weingarten` -/

/-- The twirl of the sites of `A` in all copies. -/
theorem regionCE_eq_regionTwirl (r : ℕ) (A : Finset (Fin n)) :
    regionCE (q := q) r 0 α A = regionTwirl (↥A → Fin q) r (regionCopiesEquiv α r A) := by
  refine groupTwirl_eq_regionTwirl_of_copyRange (glueGP α r) A ((parRepA r 0 α).comp (regionRep A))
    (glueCopyRange_zero_right r A) (Equiv.refl (↥A → Fin q)) (regionCopiesEquiv α r A) (fun _ _ => rfl) fun x y =>
      (regionCopiesEquiv_snd_iff α r A x y).trans (and_congr Iff.rfl ?_)
  exact ⟨fun h => Prod.ext (Subsingleton.elim _ _) h, fun h => (congrArg Prod.snd h :)⟩

/-- The range of the twirl of `A` in the first `h` copies. -/
theorem glueCopyRange_head (A : Finset (Fin n)) :
    GlueCopyRange ((headCopiesEquiv (n := n) (q := q) h t α).trans (glueGP RefT h)) A
      (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A))) := by
  have hπ : ∀ u : UG (↥A → Fin q),
      (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A)) u : MatI) =
        glueCopyMat ((headCopiesEquiv h t α).trans (glueGP RefT h)) A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) := by
    intro u
    ext x y
    exact congrFun (congrFun (parRep_kron_eq_glueCopyMat (α := RefT) h A
      (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) (headCopiesEquiv h t α x)) (headCopiesEquiv h t α y)
  exact ⟨fun u => ⟨u, hπ u⟩, fun u => ⟨u, hπ u⟩⟩

/-- The range of the twirl of `A` in the last `t` copies. -/
theorem glueCopyRange_tail (A : Finset (Fin n)) :
    GlueCopyRange ((tailCopiesEquiv (n := n) (q := q) h t α).trans (glueGP RefH t)) A
      (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A))) := by
  have hπ : ∀ u : UG (↥A → Fin q),
      (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A)) u : MatI) =
        glueCopyMat ((tailCopiesEquiv h t α).trans (glueGP RefH t)) A (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ) := by
    intro u
    ext x y
    exact congrFun (congrFun (parRep_kron_eq_glueCopyMat (α := RefH) t A
      (u : Matrix (↥A → Fin q) (↥A → Fin q) ℂ)) (tailCopiesEquiv h t α x)) (tailCopiesEquiv h t α y)
  exact ⟨fun u => ⟨u, hπ u⟩, fun u => ⟨u, hπ u⟩⟩

theorem pullMap_head_regionCE_eq (A : Finset (Fin n)) :
    Rqc.pullMap (headCopiesEquiv h t α) (regionCE (q := q) h 0 RefT A) =
      regionTwirl (↥A → Fin q) h (headE (regionCopiesEquiv α (h + t) A)) := by
  have hD : Rqc.pullMap (headCopiesEquiv h t α) (regionCE (q := q) h 0 RefT A) =
      Rqc.groupTwirl (haar (↥A → Fin q))
        (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A))) := Rqc.pullMap_groupTwirl _ _ _
  rw [hD]
  refine groupTwirl_eq_regionTwirl_of_copyRange _ A _ (glueCopyRange_head h t α A) (Equiv.refl (↥A → Fin q))
    (headE (regionCopiesEquiv α (h + t) A)) (fun _ _ => rfl) fun x y => ?_
  show ((fun j : Fin t => restrictB A (x.1.1 (Fin.natAdd h j))),
        ((fun m : Fin (h + t) => restrictB Aᶜ (x.1.1 m)), x.2)) =
      ((fun j : Fin t => restrictB A (y.1.1 (Fin.natAdd h j))),
        ((fun m : Fin (h + t) => restrictB Aᶜ (y.1.1 m)), y.2)) ↔
    (∀ m : Fin h, AgreeOff A (x.1.1 (Fin.castAdd t m)) (y.1.1 (Fin.castAdd t m))) ∧
      ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin t => x.1.1 (Fin.natAdd h j)), x.2)) =
        ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin t => y.1.1 (Fin.natAdd h j)), y.2))
  simp only [Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨hA, hc, hr⟩
    refine ⟨fun m => agreeOff_iff_compl.2 (congrFun hc _), funext fun j => ?_, hr⟩
    exact (eq_iff_agreeOff_restrictB A).2 ⟨agreeOff_iff_compl.2 (congrFun hc _), congrFun hA j⟩
  · rintro ⟨h0, hj, hr⟩
    refine ⟨funext fun j => congrArg (restrictB A) (congrFun hj j), funext fun m => ?_, hr⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) m
    · exact agreeOff_iff_compl.1 (h0 i)
    · exact congrArg (restrictB Aᶜ) (congrFun hj j)

theorem pullMap_tail_regionCE_eq (A : Finset (Fin n)) :
    Rqc.pullMap (tailCopiesEquiv h t α) (regionCE (q := q) t 0 RefH A) =
      regionTwirl (↥A → Fin q) t (tailE (regionCopiesEquiv α (h + t) A)) := by
  have hD : Rqc.pullMap (tailCopiesEquiv h t α) (regionCE (q := q) t 0 RefH A) =
      Rqc.groupTwirl (haar (↥A → Fin q))
        (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A))) := Rqc.pullMap_groupTwirl _ _ _
  rw [hD]
  refine groupTwirl_eq_regionTwirl_of_copyRange _ A _ (glueCopyRange_tail h t α A) (Equiv.refl (↥A → Fin q))
    (tailE (regionCopiesEquiv α (h + t) A)) (fun _ _ => rfl) fun x y => ?_
  show ((fun j : Fin h => restrictB A (x.1.1 (Fin.castAdd t j))),
        ((fun m : Fin (h + t) => restrictB Aᶜ (x.1.1 m)), x.2)) =
      ((fun j : Fin h => restrictB A (y.1.1 (Fin.castAdd t j))),
        ((fun m : Fin (h + t) => restrictB Aᶜ (y.1.1 m)), y.2)) ↔
    (∀ m : Fin t, AgreeOff A (x.1.1 (Fin.natAdd h m)) (y.1.1 (Fin.natAdd h m))) ∧
      ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin h => x.1.1 (Fin.castAdd t j)), x.2)) =
        ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin h => y.1.1 (Fin.castAdd t j)), y.2))
  simp only [Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨hA, hc, hr⟩
    refine ⟨fun m => agreeOff_iff_compl.2 (congrFun hc _), funext fun j => ?_, hr⟩
    exact (eq_iff_agreeOff_restrictB A).2 ⟨agreeOff_iff_compl.2 (congrFun hc _), congrFun hA j⟩
  · rintro ⟨h0, hj, hr⟩
    refine ⟨funext fun j => congrArg (restrictB A) (congrFun hj j), funext fun m => ?_, hr⟩
    refine Fin.addCases (fun j => ?_) (fun i => ?_) m
    · exact congrArg (restrictB Aᶜ) (congrFun hj j)
    · exact agreeOff_iff_compl.1 (h0 i)

/-- The sites of `A` and the other sites of each of the first `h` copies. -/
def headSplitEquiv (A : Finset (Fin n)) :
    PReg n q (h + t) 0 × α ≃ (Fin h → (↥A → Fin q) × (↥Aᶜ → Fin q)) × ((Fin t → Reg n q) × α) :=
  (splitCopiesEquiv h t α).trans ((Equiv.piCongrRight fun _ : Fin h => regionSplit A).prodCongr (Equiv.refl _))

theorem pullMap_head_regionCE_eq' (A : Finset (Fin n)) :
    Rqc.pullMap (headCopiesEquiv h t α) (regionCE (q := q) h 0 RefT A) =
      regionTwirl (↥A → Fin q) h (partE (headSplitEquiv h t α A)) := by
  have hD : Rqc.pullMap (headCopiesEquiv h t α) (regionCE (q := q) h 0 RefT A) =
      Rqc.groupTwirl (haar (↥A → Fin q))
        (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep A))) := Rqc.pullMap_groupTwirl _ _ _
  rw [hD]
  refine groupTwirl_eq_regionTwirl_of_copyRange _ A _ (glueCopyRange_head h t α A) (Equiv.refl (↥A → Fin q))
    (partE (headSplitEquiv h t α A)) (fun _ _ => rfl) fun x y => ?_
  show ((fun m : Fin h => restrictB Aᶜ (x.1.1 (Fin.castAdd t m))),
        ((fun j : Fin t => x.1.1 (Fin.natAdd h j)), x.2)) =
      ((fun m : Fin h => restrictB Aᶜ (y.1.1 (Fin.castAdd t m))),
        ((fun j : Fin t => y.1.1 (Fin.natAdd h j)), y.2)) ↔
    (∀ m : Fin h, AgreeOff A (x.1.1 (Fin.castAdd t m)) (y.1.1 (Fin.castAdd t m))) ∧
      ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin t => x.1.1 (Fin.natAdd h j)), x.2)) =
        ((Fin.elim0 : Fin 0 → Reg n q), ((fun j : Fin t => y.1.1 (Fin.natAdd h j)), y.2))
  constructor
  · intro hxy
    exact ⟨fun m => agreeOff_iff_compl.2 (congrFun (congrArg Prod.fst hxy) m),
      Prod.ext rfl (congrArg Prod.snd hxy :)⟩
  · rintro ⟨h0, h1⟩
    exact Prod.ext (funext fun m => agreeOff_iff_compl.1 (h0 m)) (congrArg Prod.snd h1 :)

/-- A configuration of all sites, as a function on the full set of sites. -/
def univRegEquiv : (↥(Finset.univ : Finset (Fin n)) → Fin q) ≃ Reg n q where
  toFun f k := f ⟨k, Finset.mem_univ k⟩
  invFun x k := x k
  left_inv _ := rfl
  right_inv _ := rfl

theorem pullMap_head_haarCE_eq' (A : Finset (Fin n)) :
    Rqc.pullMap (headCopiesEquiv h t α) (haarCE (n := n) (q := q) h 0 RefT) =
      regionTwirl ((↥A → Fin q) × (↥Aᶜ → Fin q)) h (headSplitEquiv h t α A) := by
  have hD : Rqc.pullMap (headCopiesEquiv h t α) (regionCE (q := q) h 0 RefT Finset.univ) =
      Rqc.groupTwirl (haar (↥(Finset.univ : Finset (Fin n)) → Fin q))
        (Rqc.pullRep (headCopiesEquiv h t α) ((parRepA h 0 RefT).comp (regionRep Finset.univ))) :=
    Rqc.pullMap_groupTwirl _ _ _
  rw [haarCE_eq_regionCE_univ, hD]
  refine groupTwirl_eq_regionTwirl_of_copyRange _ Finset.univ _ (glueCopyRange_head h t α Finset.univ)
    (univRegEquiv.trans (regionSplit A)) (headSplitEquiv h t α A) (fun _ _ => rfl) fun x y => ?_
  constructor
  · intro hxy
    exact ⟨fun _ k hk => absurd (Finset.mem_univ k) hk, Prod.ext rfl hxy⟩
  · rintro ⟨-, h1⟩
    exact (congrArg Prod.snd h1 :)

/-! ## The bound for one large block -/

/-- **One block, completely positive order.** For `2 (h + t)² ≤ q^|A|`, the twirl of the sites of `A` in all copies is at
most `6 (h + t choose h) q^(2 h |Aᶜ|)` times the product of the global twirl of the first `h` copies and of the twirl of
the sites of `A` in the last `t` copies. -/
theorem regionCE_cpLe_headTail (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : 2 * (h + t) ^ 2 ≤ q ^ A.card) :
    Rqc.CPLe (regionCE (q := q) (h + t) 0 α A)
      (((6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ (Aᶜ).card) ^ (2 * h) : ℝ) : ℂ) •
        (Rqc.pullMap (headCopiesEquiv h t α) (haarCE h 0 RefT) ∘ₗ
          Rqc.pullMap (tailCopiesEquiv h t α) (regionCE t 0 RefH A))) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hcard : Fintype.card (↥A → Fin q) = q ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hcard' : (Fintype.card (↥Aᶜ → Fin q) : ℝ) = (q : ℝ) ^ (Aᶜ).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  have hD : 2 * (h + t) ^ 2 ≤ Fintype.card (↥A → Fin q) := hA.trans_eq hcard.symm
  have hD' : 2 * h ^ 2 ≤ Fintype.card (↥A → Fin q) := by nlinarith only [hD, Nat.zero_le h, Nat.zero_le t]
  have h1 := Rqc.Weingarten.regionTwirl_cpLe_split hD (regionCopiesEquiv α (h + t) A)
  have h2 := Rqc.Weingarten.regionTwirl_cpLe_extend hD' (headSplitEquiv h t α A)
  rw [← regionCE_eq_regionTwirl, ← pullMap_head_regionCE_eq, ← pullMap_tail_regionCE_eq] at h1
  rw [← pullMap_head_regionCE_eq', ← pullMap_head_haarCE_eq', hcard'] at h2
  have hcp : Rqc.IsCP (Rqc.pullMap (tailCopiesEquiv h t α) (regionCE (q := q) t 0 RefH A)) := by
    rw [pullMap_tail_regionCE_eq]
    exact Rqc.Weingarten.isCP_regionTwirl _
  have h3 := Rqc.CPLe.comp_right hcp h2
  rw [LinearMap.smul_comp] at h3
  have hc0 : (0 : ℝ) ≤ 3 * ((h + t).choose h : ℝ) := by positivity
  have h4 := h1.trans (h3.smul (Rqc.Weingarten.zero_le_ofReal hc0))
  rw [smul_smul, ← Complex.ofReal_mul] at h4
  have e1 : 3 * ((h + t).choose h : ℝ) * (2 * ((q : ℝ) ^ (Aᶜ).card) ^ (2 * h)) =
      6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ (Aᶜ).card) ^ (2 * h) := by ring
  rwa [e1] at h4

/-- The twirl of the sites of `A` in the last `t` copies, as a group twirl. -/
theorem pullMap_tail_regionCE_eq_groupTwirl (A : Finset (Fin n)) :
    Rqc.pullMap (tailCopiesEquiv h t α) (regionCE (q := q) t 0 RefH A) =
      Rqc.groupTwirl (haar (↥A → Fin q))
        (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A))) :=
  Rqc.pullMap_groupTwirl _ _ _

theorem isCondExp_pullMap_head :
    Rqc.IsCondExp (Rqc.pullMap (headCopiesEquiv h t α) (haarCE (n := n) (q := q) h 0 RefT)) := by
  rw [pullMap_head_haarCE_eq]
  exact Rqc.isCondExp_groupTwirl _ _

theorem isCondExp_pullMap_tail (A : Finset (Fin n)) :
    Rqc.IsCondExp (Rqc.pullMap (tailCopiesEquiv h t α) (regionCE (q := q) t 0 RefH A)) := by
  rw [pullMap_tail_regionCE_eq_groupTwirl]
  exact Rqc.isCondExp_groupTwirl _ _

/-- The twirl of the first `h` copies commutes with that of the sites of `A` in the last `t` copies. -/
theorem pullMap_head_tail_comm (A : Finset (Fin n)) (X : MatI) :
    Rqc.pullMap (headCopiesEquiv h t α) (haarCE h 0 RefT)
        (Rqc.pullMap (tailCopiesEquiv h t α) (regionCE t 0 RefH A) X) =
      Rqc.pullMap (tailCopiesEquiv h t α) (regionCE t 0 RefH A)
        (Rqc.pullMap (headCopiesEquiv h t α) (haarCE h 0 RefT) X) := by
  have hr : ∀ u : UG (↥A → Fin q),
      (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A)) u : MatI) =
        (tailRep h t α (regionRep A u) : MatI) := fun u => rfl
  have hc : ∀ (U : UG (Reg n q)) (u : UG (↥A → Fin q)), (headRep h t α U : MatI) *
        (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A)) u : MatI) =
      (Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A)) u : MatI) *
        (headRep h t α U : MatI) := by
    intro U u
    rw [hr u]
    exact headRep_comm_tailRep h t α U (regionRep A u)
  have hG := Rqc.groupTwirl_comm_of_commute (haar (Reg n q)) (haar (↥A → Fin q)) (π := headRep h t α)
    (σ := Rqc.pullRep (tailCopiesEquiv h t α) ((parRepA t 0 RefH).comp (regionRep A))) hc X
  have eH := pullMap_head_haarCE_eq (n := n) (q := q) h t α
  have eT := pullMap_tail_regionCE_eq_groupTwirl (q := q) h t α A
  exact (congrArg₂ (fun (E F : MatI →ₗ[ℂ] MatI) => E (F X)) eH eT).trans
    (hG.trans (congrArg₂ (fun (E F : MatI →ₗ[ℂ] MatI) => F (E X)) eH eT).symm)

/-- The squared norm after both twirls, in terms of `dropCopies`. -/
theorem hsN_pullMap_head_tail (A : Finset (Fin n)) (W : MatI) :
    hsN ((Rqc.pullMap (headCopiesEquiv h t α) (haarCE h 0 RefT) ∘ₗ
        Rqc.pullMap (tailCopiesEquiv h t α) (regionCE t 0 RefH A)) W) =
      hsN (regionCE t 0 RefH A (dropCopies h t α W)) := by
  rw [LinearMap.comp_apply, pullMap_head_tail_comm]
  exact hsN_submatrix_relabel (tailCopiesEquiv h t α) (regionCE t 0 RefH A (dropCopies h t α W))

/-- One block, squared norms. -/
theorem hsN_regionCE_add_le (hq : 1 ≤ q) (A : Finset (Fin n)) (hA : 2 * (h + t) ^ 2 ≤ q ^ A.card) {W : MatI}
    (hW : W.PosSemidef) :
    hsN (regionCE (h + t) 0 α A W) ≤ 6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ (Aᶜ).card) ^ (2 * h) *
      hsN (regionCE t 0 RefH A (dropCopies h t α W)) :=
  (hsN_le_of_cpLe (isCondExp_regionCE (q := q) (h + t) 0 α A)
    ((isCondExp_pullMap_head h t α).comp_of_comm (isCondExp_pullMap_tail h t α A) (pullMap_head_tail_comm h t α A))
    (regionCE_cpLe_headTail h t α hq A hA) hW).trans_eq
      (congrArg (fun r : ℝ => 6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ (Aᶜ).card) ^ (2 * h) * r)
        (hsN_pullMap_head_tail h t α A W))

/-- The twirl of one block of a partition can be applied last. -/
theorem partCE_eq_regionCE_erase (r : ℕ) (β : Type*) [Fintype β] [DecidableEq β] {P : List (Finset (Fin n))}
    (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P) (X : Matrix (PReg n q r 0 × β) (PReg n q r 0 × β) ℂ) :
    partCE r β P X = regionCE r 0 β B (partCE r β (P.erase B) X) := by
  have hperm : P.Perm (B :: P.erase B) := List.perm_cons_erase hB
  obtain ⟨hdis, -⟩ := List.pairwise_cons.1 (hP.perm hperm).1
  rw [partCE_perm r β hP.1 hperm, siteTw_partCE_cons, siteTw_regionCE_partCE_comm r β hdis]

/-- **Removing `h` of `h + t` copies.** For a partition `P` of the sites, a block `B` of `P` with `2 (h + t)² ≤ q^|B|`
and `Z ⪰ 0` on `h + t` copies, the squared norm after the twirls of the blocks is at most
`6 (h + t choose h) q^(2 h |Bᶜ|)` times the same quantity for `dropCopies Z` on `t` copies. -/
theorem hsN_partCE_add_le (hq : 1 ≤ q) {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P)
    (hBq : 2 * (h + t) ^ 2 ≤ q ^ B.card) {Z : Matrix (PReg n q (h + t) 0 × α) (PReg n q (h + t) 0 × α) ℂ}
    (hZ : Z.PosSemidef) :
    hsN (partCE (h + t) α P Z) ≤ 6 * ((h + t).choose h : ℝ) * ((q : ℝ) ^ (Bᶜ).card) ^ (2 * h) *
      hsN (partCE t ((Fin h → Reg n q) × α) P (dropCopies h t α Z)) := by
  have hP'' : (P.erase B).Pairwise Disjoint := (List.pairwise_cons.1 (hP.perm (List.perm_cons_erase hB)).1).2
  have hW : (partCE (h + t) α (P.erase B) Z).PosSemidef := (isCondExp_partCE (h + t) α hP'').posSemidef Z hZ
  have h1 := hsN_regionCE_add_le h t α hq B hBq hW
  rwa [← partCE_eq_regionCE_erase (h + t) α hP hB, dropCopies_partCE, ← partCE_eq_regionCE_erase t RefH hP hB] at h1

end StrongKDesign

end
