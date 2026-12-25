import RqcLean.Entropy.Sector.PositiveLift
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls
import Misc.RqcLean.Channel.CellDepolariser

/-!
# Relative-error `k`-designs: depolarising copies on regions

The register `PReg n q t 0 × α` consists of `t` copies of `n` sites and a reference `α`; a cell is a pair (copy, site).
The map `cdep Q` replaces the cells of `Q` by the maximally mixed state. This file proves how it interacts with the
twirl `regionCE t 0 α R` over a Haar unitary on the sites of `R`, applied to all copies.

## Main results

* `isCondExp_cdep`, `cdep_cdep`: `cdep Q` is a conditional expectation and `cdep Q ∘ cdep Q' = cdep (Q ∪ Q')`.
* `regionCE_cdep_univ`, `cdep_univ_regionCE_of_subset`: depolarising all copies of `R` absorbs the twirls on `R' ⊆ R`.
* `cdep_regionCE_comm`: `cdep (s ×ˢ R)` commutes with the twirl on a region disjoint from `R`.
* `regionCE_cdep_of_fixed`: depolarising some copies of `R` preserves invariance under the twirl on `R`.

## Proof idea

The operator `copyOp M` acts with the matrix `M m` on copy `m`. A unitary `V^{⊗t}` on `R` is the product of its factors
on the copies in `s`, which commute with the range of `cdep (s ×ˢ R)` (`partOp_mul_cdep`), and of the factors on the
other copies, which are fixed by `cdep (s ×ˢ R)` (`cdep_copyOp`). Both statements reduce to algebra of conditional
expectations; no integral is computed.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Operators that act on each copy separately -/

section CopyOp

variable {t}

/-- The operator that acts with `M m` on copy `m` and trivially on the reference. -/
def copyOp (M : Fin t → Matrix (Reg n q) (Reg n q) ℂ) : MatA :=
  Matrix.of fun x y => (∏ m, M m (x.1.1 m) (y.1.1 m)) * if x.2 = y.2 then 1 else 0

omit [Fintype α] in
/-- The entries of `copyOp M` are products of entries of the `M m`, diagonal in the reference. -/
theorem copyOp_apply (M : Fin t → Matrix (Reg n q) (Reg n q) ℂ) (x y : PReg n q t 0 × α) :
    copyOp α M x y = (∏ m, M m (x.1.1 m) (y.1.1 m)) * if x.2 = y.2 then 1 else 0 := rfl

/-- Operators that act on each copy separately are multiplied copy by copy. -/
theorem copyOp_mul (M N : Fin t → Matrix (Reg n q) (Reg n q) ℂ) :
    copyOp α M * copyOp α N = copyOp α fun m => M m * N m := by
  ext ⟨⟨x, x'⟩, a⟩ ⟨⟨y, y'⟩, b⟩
  rw [Matrix.mul_apply, copyOp_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [copyOp_apply, Matrix.mul_apply, Fintype.sum_unique]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by rw [ite_eq_right (Ne.symm hc)]; simp)
    (fun h => absurd (Finset.mem_univ _) h), Finset.prod_mul_distrib, ite_eq_left rfl]
  ring

omit [Fintype α] in
/-- The identity on every copy is the identity. -/
theorem copyOp_one : copyOp α (fun _ : Fin t => (1 : Matrix (Reg n q) (Reg n q) ℂ)) = 1 := by
  ext ⟨⟨x, x'⟩, a⟩ ⟨⟨y, y'⟩, b⟩
  obtain rfl : x' = y' := Subsingleton.elim _ _
  rw [copyOp_apply]
  by_cases hx : x = y
  · subst hx
    by_cases hab : a = b
    · subst hab
      simp
    · rw [Matrix.one_apply_ne fun h => hab (congrArg Prod.snd h), ite_eq_right hab, mul_zero]
  · obtain ⟨m, hm⟩ := Function.ne_iff.1 hx
    have h0 : ∏ m, (1 : Matrix (Reg n q) (Reg n q) ℂ) (x m) (y m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (Matrix.one_apply_ne hm)
    rw [Matrix.one_apply_ne fun h => hx (congrArg (fun z => z.1.1) h)]
    exact mul_eq_zero_of_left h0 _

/-- A unitary on `R` applied to all copies, `U^{⊗t} ⊗ 1`, acts with the same matrix on every copy. -/
theorem coe_parRepA_regionRep (R : Finset (Fin n)) (u : UG (↥R → Fin q)) :
    ((parRepA t 0 α).comp (regionRep R) u : MatA) =
      copyOp α fun _ => embedRegion R (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) := by
  ext x y
  show parRep t 0 _ x.1 y.1 * (1 : Matrix α α ℂ) x.2 y.2 = _
  simp [parRep, copyOp_apply, Matrix.one_apply]

/-- The unitary `u` on the sites of `R`, applied to the copies in `s` only. -/
def partOp (s : Finset (Fin t)) (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) : MatA :=
  copyOp α fun m => if m ∈ s then embedRegion R u else 1

/-- If `u v = 1`, then `u` and `v`, applied to the same copies, are inverse to each other. -/
theorem partOp_mul_partOp (s : Finset (Fin t)) (R : Finset (Fin n)) (u v : Matrix (↥R → Fin q) (↥R → Fin q) ℂ)
    (h : u * v = 1) : partOp α s R u * partOp α s R v = 1 := by
  rw [partOp, partOp, copyOp_mul, ← copyOp_one]
  congr 1
  funext m
  by_cases hm : m ∈ s
  · rw [ite_eq_left hm, ite_eq_left hm, embedRegion_mul, h, embedRegion_one]
  · rw [ite_eq_right hm, ite_eq_right hm, Matrix.one_mul]

/-- Applying `u` to the copies in `s` and to those outside `s` applies it to all copies. -/
theorem partOp_mul_partOp_compl (s : Finset (Fin t)) (R : Finset (Fin n))
    (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    partOp α s R u * partOp α sᶜ R u = copyOp α fun _ => embedRegion R u := by
  rw [partOp, partOp, copyOp_mul]
  congr 1
  funext m
  by_cases hm : m ∈ s
  · rw [ite_eq_left hm, ite_eq_right (by simpa using hm), Matrix.mul_one]
  · rw [ite_eq_right hm, ite_eq_left (by simpa using hm), Matrix.one_mul]

end CopyOp

/-! ## The depolariser on the parallel register -/

/-- The parallel register as a register of cells (copy, site), with spectator the reference. -/
def cellE : PReg n q t 0 × α ≃ (Fin t × Fin n → Fin q) × ((Fin 0 → Reg n q) × α) where
  toFun x := (fun z => x.1.1 z.1 z.2, x.1.2, x.2)
  invFun y := ((fun m i => y.1 (m, i), y.2.1), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `cdep Q` replaces the cells (copy, site) in `Q` by the maximally mixed state. -/
def cdep (Q : Finset (Fin t × Fin n)) : MatA →ₗ[ℂ] MatA := Rqc.pullMap (cellE t α) (cellDep Q)

/-- `cdep Q` is a conditional expectation if there is a configuration of the cells. -/
theorem isCondExp_cdep_aux [Nonempty (Fin t × Fin n → Fin q)] (Q : Finset (Fin t × Fin n)) :
    Rqc.IsCondExp (cdep (q := q) t α Q) :=
  (isCondExp_cellDep Q).pullMap _

/-- **The depolariser of a set of cells is a conditional expectation.** -/
theorem isCondExp_cdep (hq : 1 ≤ q) (Q : Finset (Fin t × Fin n)) : Rqc.IsCondExp (cdep (q := q) t α Q) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact isCondExp_cdep_aux t α Q

omit [Fintype α] [DecidableEq α] in
/-- **Depolarising `Q'` and then `Q` depolarises `Q ∪ Q'`.** -/
theorem cdep_cdep (hq : 1 ≤ q) (Q Q' : Finset (Fin t × Fin n)) (X : MatA) :
    cdep t α Q (cdep t α Q' X) = cdep t α (Q ∪ Q') X := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simp only [cdep, Rqc.pullMap_apply, Rqc.submatrix_submatrix_symm, cellDep_cellDep]

omit [Fintype α] [DecidableEq α] in
/-- Without configurations of the cells there are no matrix entries. -/
theorem subsingleton_of_isEmpty_cells (h : IsEmpty (Fin t × Fin n → Fin q)) : Subsingleton MatA := by
  have : IsEmpty (PReg n q t 0 × α) := ⟨fun x => h.elim (cellE t α x).1⟩
  infer_instance

/-! ## Operators on some copies and the depolariser -/

section Local

/-- `M` acts trivially on the sites of `R`: it is diagonal there and does not depend on the common value. -/
def TrivialOnSites (R : Finset (Fin n)) (M : Matrix (Reg n q) (Reg n q) ℂ) : Prop :=
  (∀ x y, (¬ ∀ i ∈ R, x i = y i) → M x y = 0) ∧
    ∀ a x y, (∀ i ∈ R, x i = y i) → M (R.piecewise a x) (R.piecewise a y) = M x y

/-- An operator on a region `R'` acts trivially on every region `R` disjoint from `R'`. -/
theorem trivialOnSites_embedRegion {R R' : Finset (Fin n)} (h : Disjoint R R')
    (u : Matrix (↥R' → Fin q) (↥R' → Fin q) ℂ) : TrivialOnSites R (embedRegion R' u) := by
  refine ⟨fun x y hxy => ite_eq_right fun hA => hxy fun i hi => hA i (Finset.disjoint_left.1 h hi),
    fun a x y hxy => ?_⟩
  have hr : ∀ z : Reg n q, restrictB R' (R.piecewise a z) = restrictB R' z := fun z => funext fun i =>
    R.piecewise_eq_of_notMem a z (Finset.disjoint_right.1 h i.2)
  have hA : AgreeOff R' (R.piecewise a x) (R.piecewise a y) ↔ AgreeOff R' x y := by
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    by_cases hi : i ∈ R
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Finset.piecewise_eq_of_mem _ _ _ hi]
      exact iff_of_true rfl (hxy i hi)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi]
  simp only [embedRegion, Matrix.of_apply, hr]
  exact if_congr hA rfl rfl

/-- The identity acts trivially on every region. -/
theorem trivialOnSites_one (R : Finset (Fin n)) : TrivialOnSites R (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
  have h := trivialOnSites_embedRegion (q := q) (Finset.disjoint_empty_right R) 1
  rwa [embedRegion_one] at h

variable {t}

omit [Fintype α] in
/-- An operator that acts trivially on `R` in every copy of `s` is fixed by `cdep (s ×ˢ R)`. -/
theorem cdep_copyOp [Nonempty (Fin t × Fin n → Fin q)] {R : Finset (Fin n)} (s : Finset (Fin t))
    {M : Fin t → Matrix (Reg n q) (Reg n q) ℂ} (hM : ∀ m ∈ s, TrivialOnSites R (M m)) :
    cdep t α (s ×ˢ R) (copyOp α M) = copyOp α M := by
  have h : cellDep (s ×ˢ R) ((copyOp α M).submatrix (cellE t α).symm (cellE t α).symm) =
      (copyOp α M).submatrix (cellE t α).symm (cellE t α).symm := by
    refine cellDep_eq_self (fun x y hxy => ?_) fun a x y hxy => ?_
    · push Not at hxy
      obtain ⟨⟨m, i⟩, hz, hne⟩ := hxy
      obtain ⟨hm, hi⟩ := Finset.mem_product.1 hz
      rw [submatrix_apply, copyOp_apply, Finset.prod_eq_zero (Finset.mem_univ m), zero_mul]
      exact (hM m hm).1 _ _ fun h => hne (h i hi)
    · rw [submatrix_apply, submatrix_apply, copyOp_apply, copyOp_apply]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      by_cases hm : m ∈ s
      · have hov : ∀ z : Fin t × Fin n → Fin q, (fun i => (s ×ˢ R).piecewise a z (m, i)) =
            R.piecewise (fun i => a (m, i)) fun i => z (m, i) := fun z => funext fun i => by
          simp only [Finset.piecewise, Finset.mem_product, hm, true_and]
        show M m (fun i => (s ×ˢ R).piecewise a x.1 (m, i)) (fun i => (s ×ˢ R).piecewise a y.1 (m, i)) = _
        rw [hov, hov]
        exact (hM m hm).2 _ _ _ fun i hi => hxy (m, i) (Finset.mem_product.2 ⟨hm, hi⟩)
      · have hov : ∀ z : Fin t × Fin n → Fin q, (fun i => (s ×ˢ R).piecewise a z (m, i)) =
            fun i => z (m, i) := fun z => funext fun i => by
          simp only [Finset.piecewise, Finset.mem_product, hm, false_and, ite_false]
        show M m (fun i => (s ×ˢ R).piecewise a x.1 (m, i)) (fun i => (s ×ˢ R).piecewise a y.1 (m, i)) = _
        rw [hov, hov]
        rfl
  rw [cdep, Rqc.pullMap_apply, h, Rqc.submatrix_symm_submatrix]

/-- An operator on `R` in the copies of `s` commutes with the range of `cdep (s ×ˢ R)`. -/
theorem partOp_mul_cdep (s : Finset (Fin t)) (R : Finset (Fin n)) (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ)
    (X : MatA) : partOp α s R u * cdep t α (s ×ˢ R) X = cdep t α (s ×ˢ R) X * partOp α s R u := by
  have h := cellDep_commute_of_actsIn (Q := s ×ˢ R)
    (K := (partOp α s R u).submatrix (cellE t α).symm (cellE t α).symm) ?_ ?_
    (X.submatrix (cellE t α).symm (cellE t α).symm)
  · have h' := congrArg (fun Y => Y.submatrix (cellE t α) (cellE t α)) h
    simp only [← Rqc.submatrix_mul_submatrix_equiv, Rqc.submatrix_symm_submatrix] at h'
    exact h'
  · intro x y hxy
    rw [submatrix_apply, partOp, copyOp_apply] at hxy
    refine ⟨fun z hz => ?_, Prod.ext (Subsingleton.elim _ _) ?_⟩
    · have h0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hxy) z.1 (Finset.mem_univ _)
      by_cases hs : z.1 ∈ s
      · rw [ite_eq_left hs] at h0
        by_contra hne
        exact h0 (ite_eq_right fun hA => hne (hA z.2 fun hi => hz (Finset.mem_product.2 ⟨hs, hi⟩)))
      · rw [ite_eq_right hs] at h0
        by_contra hne
        exact h0 (Matrix.one_apply_ne fun h' => hne (congrFun h' z.2))
    · by_contra hne
      exact right_ne_zero_of_mul hxy (ite_eq_right hne)
  · intro x y r r'
    rw [submatrix_apply, submatrix_apply, partOp, copyOp_apply, copyOp_apply]
    refine congrArg₂ (· * ·) ?_ ((ite_eq_left rfl).trans (ite_eq_left rfl).symm)
    refine Finset.prod_congr rfl fun m _ => ?_
    show (if m ∈ s then embedRegion R u else 1) (fun i => x (m, i)) (fun i => (s ×ˢ R).piecewise y x (m, i)) =
      (if m ∈ s then embedRegion R u else 1) (fun i => (s ×ˢ R).piecewise x y (m, i)) (fun i => y (m, i))
    by_cases hm : m ∈ s
    · have hov : ∀ a z : Fin t × Fin n → Fin q, (fun i => (s ×ˢ R).piecewise a z (m, i)) =
          R.piecewise (fun i => a (m, i)) fun i => z (m, i) := fun a z => funext fun i => by
        simp only [Finset.piecewise, Finset.mem_product, hm, true_and]
      have hr : ∀ a z : Reg n q, restrictB R (R.piecewise a z) = restrictB R a := fun a z => funext fun i =>
        R.piecewise_eq_of_mem a z i.2
      rw [ite_eq_left hm, hov, hov]
      simp only [embedRegion, Matrix.of_apply, hr]
      have h1 : ∀ a z : Reg n q, AgreeOff R (R.piecewise a z) z := fun a z i hi => R.piecewise_eq_of_notMem a z hi
      exact (ite_eq_left (h1 _ _).symm).trans (ite_eq_left (h1 _ _)).symm
    · have hov : ∀ a z : Fin t × Fin n → Fin q, (fun i => (s ×ˢ R).piecewise a z (m, i)) =
          fun i => z (m, i) := fun a z => funext fun i => by
        simp only [Finset.piecewise, Finset.mem_product, hm, false_and, ite_false]
      rw [ite_eq_right hm, hov, hov, Matrix.one_apply_eq, Matrix.one_apply_eq]

end Local

/-! ## Depolariser and region twirls -/

/-- **A matrix that is trivial on all copies of `R` is invariant under the twirl on `R`.** -/
theorem regionCE_cdep_univ (R : Finset (Fin n)) (X : MatA) :
    regionCE t 0 α R (cdep t α (Finset.univ ×ˢ R) X) = cdep t α (Finset.univ ×ˢ R) X := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have h := partOp_mul_cdep α Finset.univ R (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) X
  rw [coe_parRepA_regionRep]
  simpa only [partOp, Finset.mem_univ, ite_true] using h

/-- **Depolarising all copies of `R` absorbs a twirl on `R' ⊆ R`.** -/
theorem cdep_univ_regionCE_of_subset (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R' ⊆ R) (X : MatA) :
    cdep t α (Finset.univ ×ˢ R) (regionCE t 0 α R' X) = cdep t α (Finset.univ ×ˢ R) X := by
  refine (isCondExp_regionCE t 0 α R').comp_eq_of_comp_eq (isCondExp_cdep t α hq _) (fun Y => ?_) X
  have hu : cdep t α (Finset.univ ×ˢ R) Y =
      cdep t α (Finset.univ ×ˢ R') (cdep t α (Finset.univ ×ˢ R) Y) := by
    rw [cdep_cdep t α hq, Finset.union_eq_right.2 (Finset.product_subset_product_right h)]
  rw [hu, regionCE_cdep_univ]

/-- **Depolarising cells on `R` commutes with the twirl on a disjoint region.** -/
theorem cdep_regionCE_comm {R R' : Finset (Fin n)} (h : Disjoint R R') (s : Finset (Fin t)) (X : MatA) :
    cdep t α (s ×ˢ R) (regionCE t 0 α R' X) = regionCE t 0 α R' (cdep t α (s ×ˢ R) X) := by
  rcases isEmpty_or_nonempty (Fin t × Fin n → Fin q) with he | hne
  · have := subsingleton_of_isEmpty_cells t α he
    exact Subsingleton.elim _ _
  have hD := isCondExp_cdep_aux (q := q) t α (s ×ˢ R)
  refine hD.comm_of_range (isCondExp_regionCE t 0 α R') (fun Y => ?_) X
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have hY := Rqc.inRepCommutant_groupTwirl (haar (↥R' → Fin q)) ((parRepA t 0 α).comp (regionRep R')) Y u
  rw [coe_parRepA_regionRep] at hY ⊢
  have hW := cdep_copyOp α s (R := R) (M := fun _ => embedRegion R' (u : Matrix (↥R' → Fin q) (↥R' → Fin q) ℂ))
    fun _ _ => trivialOnSites_embedRegion h _
  have h1 := hD.mul_left (copyOp α fun _ => embedRegion R' (u : Matrix (↥R' → Fin q) (↥R' → Fin q) ℂ))
    (regionCE t 0 α R' Y)
  have h2 := hD.mul_right (regionCE t 0 α R' Y)
    (copyOp α fun _ => embedRegion R' (u : Matrix (↥R' → Fin q) (↥R' → Fin q) ℂ))
  rw [hW] at h1 h2
  rw [← h1, ← h2]
  exact congrArg _ hY

/-- **Depolarising some copies of `R` preserves invariance under the twirl on `R`.** -/
theorem regionCE_cdep_of_fixed {R : Finset (Fin n)} (s : Finset (Fin t)) {X : MatA} (hX : regionCE t 0 α R X = X) :
    regionCE t 0 α R (cdep t α (s ×ˢ R) X) = cdep t α (s ×ˢ R) X := by
  rcases isEmpty_or_nonempty (Fin t × Fin n → Fin q) with he | hne
  · have := subsingleton_of_isEmpty_cells t α he
    exact Subsingleton.elim _ _
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have hXu := Rqc.inRepCommutant_groupTwirl (haar (↥R → Fin q)) ((parRepA t 0 α).comp (regionRep R)) X u
  change _ * regionCE t 0 α R X = regionCE t 0 α R X * _ at hXu
  rw [hX, coe_parRepA_regionRep, ← partOp_mul_partOp_compl α s] at hXu
  rw [coe_parRepA_regionRep, ← partOp_mul_partOp_compl α s]
  refine (isCondExp_cdep_aux t α (s ×ˢ R)).comm_of_mul_comm
    (A' := partOp α s R (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ)ᴴ) (partOp_mul_cdep α s R _)
    (partOp_mul_cdep α s R _) (partOp_mul_partOp α s R _ _ (Rqc.mul_conjTranspose_self_of_mem_unitaryGroup u.2))
    (partOp_mul_partOp α s R _ _ (Rqc.conjTranspose_mul_self_of_mem_unitaryGroup u.2)) ?_ hXu
  refine cdep_copyOp α s fun m hm => ?_
  rw [ite_eq_right (by simpa using hm)]
  exact trivialOnSites_one R

end StrongKDesign

end
