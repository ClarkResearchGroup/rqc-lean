import Designs.KCopies.Step3RegionsToAll.GlueFamilies
import Designs.KCopies.HilbertSchmidt.Sweep
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.KCopies.Step3RegionsToAll.Bisection
import Designs.Weak.Relative.HigherMoments.Merging.Partitions

/-!
# Relative-error `k`-designs: algebra of region twirls

`regionCE S` is the Haar twirl over the unitaries on the sites `S`, `partCE P` the product of the twirls of the
blocks of a partition `P`, and `chanList l` the product of the gate twirls along a gate word `l`. This file collects
the algebraic rules for these maps.

* `gateCE_eq_regionCE_pair`: a gate twirl is the region twirl of the two endpoints of the edge.
* `regionCE_empty`: the twirl of the empty region is the identity.
* `regionCE_regionCE_of_subset'`: the twirl of a region absorbs the twirl of a smaller region.
* `partCE_perm`, `isCondExp_partCE`: for disjoint blocks `partCE P` does not depend on the order of the blocks and is
  a conditional expectation.
* `regionCE_partCE`, `partCE_regionCE`, `partCE_partCE_of_refines`: `partCE P` absorbs twirls inside its blocks.
* `partCE_gateCE_partCE`: twirls before a gate that are inside the gate, or inside a block and away from the gate,
  can be dropped.
* `partCE_chanList_singlesP`: the output of a word that touches every site is fixed by all single-site twirls.
* `hsRe_chanList`: the Hilbert-Schmidt adjoint of `chanList l` is `chanList l.reverse`.
* `chanList_mul_mul_of_fixed`: `chanList l` is bimodular over the matrices fixed by the global twirl.

**Proof idea.** Two group twirls agree when their representations have the same range, and a twirl fixes every matrix
that commutes with its representation. This gives the first three rules. The rules for `partCE` follow because twirls
on disjoint regions commute, so that the block in question can be moved to the front. The remaining rules are
inductions along the word.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Twirls of single regions -/

/-- The gate twirl on `e` is the region twirl of the two endpoints of `e`. -/
theorem gateCE_eq_regionCE_pair (p p' : ℕ) (e : Edge n) :
    gateCE (q := q) p p' α e = regionCE p p' α {e.1.1, e.1.2} := by
  have h₁ : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := by simp
  have h₂ : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := by simp
  have key : ∀ u : UG (Fin q × Fin q), (parRepA (n := n) p p' α).comp (gateRep e) u =
      (parRepA p p' α).comp (regionRep {e.1.1, e.1.2}) (gateLocalU e h₁ h₂ u) := fun u =>
    congrArg (parRepA p p' α) (regionRep_gateLocalU e h₁ h₂ u).symm
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (Fin q × Fin q)) (haar _) (fun u => ?_)
    (fun v => ?_) X
  · exact ⟨gateLocalU e h₁ h₂ u, congrArg Subtype.val (key u)⟩
  · have hw : ∃ w : UG (Fin q × Fin q), gateLocalU e h₁ h₂ w = v := by
      refine ⟨⟨_, Rqc.reindex_mem_unitary (edgeConf q e).symm v.2⟩, Subtype.ext ?_⟩
      exact gateLocal_edgeConf e h₁ h₂ _
    obtain ⟨w, hw⟩ := hw
    exact ⟨w, by rw [key w, hw]⟩

omit [Fintype α] in
/-- An operator on the empty region acts on the parallel register as a scalar. -/
theorem siteTw_parRep_embedRegion_empty (p p' : ℕ)
    (u : Matrix (↥(∅ : Finset (Fin n)) → Fin q) (↥(∅ : Finset (Fin n)) → Fin q) ℂ) :
    ∃ c : ℂ, parRep p p' (embedRegion ∅ u) ⊗ₖ (1 : Matrix α α ℂ) = c • 1 := by
  let d : ↥(∅ : Finset (Fin n)) → Fin q := fun k => absurd k.2 (Finset.notMem_empty _)
  have hu : u = u d d • 1 := by
    ext a b
    obtain rfl : a = d := Subsingleton.elim _ _
    obtain rfl : b = d := Subsingleton.elim _ _
    simp
  have hE : embedRegion ∅ u = u d d • (1 : Matrix (Reg n q) (Reg n q) ℂ) := by
    rw [← embedRegion_one (∅ : Finset (Fin n))]
    ext x y
    conv_lhs => rw [hu]
    simp only [embedRegion, Matrix.of_apply, Matrix.smul_apply]
    split_ifs <;> simp
  refine ⟨u d d ^ p * star (u d d) ^ p', ?_⟩
  have hP : parRep p p' (u d d • (1 : Matrix (Reg n q) (Reg n q) ℂ)) = (u d d ^ p * star (u d d) ^ p') • 1 := by
    rw [← parRep_one p p']
    ext x y
    simp only [parRep, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hE, hP, Matrix.smul_kronecker, one_kronecker_one]

/-- The twirl of the empty region is the identity. -/
theorem regionCE_empty (p p' : ℕ) : regionCE (n := n) (q := q) p p' α ∅ = LinearMap.id := by
  refine LinearMap.ext fun X => Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  obtain ⟨c, hc⟩ := siteTw_parRep_embedRegion_empty (n := n) (q := q) α p p'
    (u : Matrix (↥(∅ : Finset (Fin n)) → Fin q) (↥(∅ : Finset (Fin n)) → Fin q) ℂ)
  rw [coe_parRepA_comp_regionRep, hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- The twirl of a smaller region fixes the image of the twirl of a larger one, for every `q`. -/
theorem siteTw_regionCE_subset_fix (p p' : ℕ) {S T : Finset (Fin n)} (h : S ⊆ T)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α S (regionCE p p' α T X) = regionCE p p' α T X := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  obtain ⟨v, hv⟩ := exists_regionRep_eq_of_subset h u
  have h' := Rqc.inRepCommutant_groupTwirl (haar (↥T → Fin q)) ((parRepA p p' α).comp (regionRep T)) X v
  have e : (parRepA p p' α).comp (regionRep T) v = (parRepA p p' α).comp (regionRep S) u :=
    congrArg (parRepA p p' α) hv
  rw [e] at h'
  exact h'

/-- The twirl of a region absorbs the twirl of a smaller region: `E_T ∘ E_S = E_T` for `S ⊆ T`. -/
theorem regionCE_regionCE_of_subset' (p p' : ℕ) {S T : Finset (Fin n)} (h : S ⊆ T)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α T (regionCE p p' α S X) = regionCE p p' α T X :=
  (isCondExp_regionCE p p' α S).comp_eq_of_comp_eq (isCondExp_regionCE p p' α T)
    (siteTw_regionCE_subset_fix α p p' h) X

/-! ## Products over the blocks of a partition -/

/-- The twirl of the first block of the list is applied first. -/
theorem siteTw_partCE_cons (S : Finset (Fin n)) (P : List (Finset (Fin n))) (X : MatA) :
    partCE t α (S :: P) X = partCE t α P (regionCE t 0 α S X) := rfl

/-- For disjoint blocks `partCE P` does not depend on the order of the blocks. -/
theorem partCE_perm {P P' : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) (h : P.Perm P') :
    partCE (q := q) t α P = partCE t α P' := by
  have : Std.Symm (Disjoint : Finset (Fin n) → Finset (Fin n) → Prop) := ⟨fun _ _ h => h.symm⟩
  refine ceComp_perm h fun a ha b hb => ?_
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · exact regionCE_comm_of_disjoint t 0 α (hP.forall ha hb hab)

/-- A region twirl commutes with `partCE P` if the region is disjoint from every block. -/
theorem siteTw_regionCE_partCE_comm {S : Finset (Fin n)} {P : List (Finset (Fin n))} (h : ∀ T ∈ P, Disjoint S T)
    (X : MatA) : partCE t α P (regionCE t 0 α S X) = regionCE t 0 α S (partCE t α P X) := by
  induction P generalizing X with
  | nil => rfl
  | cons T P ih =>
    have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t 0 α (h T (by simp))) X
    simp only [LinearMap.comp_apply] at hc
    rw [siteTw_partCE_cons, siteTw_partCE_cons, ← hc, ih fun T' hT' => h T' (by simp [hT'])]

/-- For disjoint blocks `partCE P` is a conditional expectation. -/
theorem isCondExp_partCE {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) :
    Rqc.IsCondExp (partCE (q := q) t α P) := by
  induction P with
  | nil => exact Rqc.isCondExp_linearMap_id
  | cons S P ih =>
    obtain ⟨hS, hP⟩ := List.pairwise_cons.1 hP
    exact (ih hP).comp_of_comm (isCondExp_regionCE t 0 α S) (siteTw_regionCE_partCE_comm t α hS)

/-- `partCE P` absorbs an earlier twirl inside one of its blocks. -/
theorem partCE_regionCE {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) {A S : Finset (Fin n)} (hA : A ∈ P)
    (hS : S ⊆ A) (X : MatA) : partCE t α P (regionCE t 0 α S X) = partCE t α P X := by
  rw [partCE_perm t α hP (List.perm_cons_erase hA), siteTw_partCE_cons, siteTw_partCE_cons,
    regionCE_regionCE_of_subset' α t 0 hS]

/-- A twirl inside a block of `P` fixes the image of `partCE P`. -/
theorem regionCE_partCE {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) {A S : Finset (Fin n)} (hA : A ∈ P)
    (hS : S ⊆ A) (X : MatA) : regionCE t 0 α S (partCE t α P X) = partCE t α P X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_regionCE t 0 α S).trace_mul, (isCondExp_partCE t α hP).trace_mul, partCE_regionCE t α hP hA hS,
    ← (isCondExp_partCE t α hP).trace_mul]

/-- If every block of `L` lies in a block of `P`, then `partCE L` fixes the image of `partCE P`. -/
theorem partCE_partCE_of_refines {P L : List (Finset (Fin n))} (hP : P.Pairwise Disjoint)
    (hL : ∀ S ∈ L, ∃ A ∈ P, S ⊆ A) (X : MatA) : partCE t α L (partCE t α P X) = partCE t α P X := by
  induction L with
  | nil => rfl
  | cons S L ih =>
    obtain ⟨A, hA, hS⟩ := hL S (by simp)
    rw [siteTw_partCE_cons, regionCE_partCE t α hP hA hS, ih fun T hT => hL T (by simp [hT])]

/-- In `partCE P ∘ E_e ∘ partCE L` the factor `partCE L` can be dropped if every block of `L` lies in the edge `e`, or
is disjoint from `e` and lies in a block of `P`. -/
theorem partCE_gateCE_partCE {P L : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) (e : Edge n)
    (hL : ∀ S ∈ L, S ⊆ {e.1.1, e.1.2} ∨ (Disjoint S {e.1.1, e.1.2} ∧ ∃ A ∈ P, S ⊆ A)) (X : MatA) :
    partCE t α P (gateCE t 0 α e (partCE t α L X)) = partCE t α P (gateCE t 0 α e X) := by
  induction L generalizing X with
  | nil => rfl
  | cons S L ih =>
    rw [siteTw_partCE_cons, ih fun T hT => hL T (by simp [hT]), gateCE_eq_regionCE_pair]
    rcases hL S (by simp) with h | ⟨h, A, hA, hS⟩
    · rw [regionCE_regionCE_of_subset' α t 0 h]
    · have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t 0 α h) X
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, partCE_regionCE t α hP hA hS]

/-! ## Gate words -/

/-- The output of a word that touches the site `x` is fixed by the twirl of `x`, for `t` copies of the unitary and
`t'` of its conjugate. -/
theorem siteTw_regionCE_singleton_chanList {t' : ℕ} {x : Fin n} (l : List (Edge n))
    (hl : ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x) (X : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    regionCE t t' α {x} (chanList t t' α l X) = chanList t t' α l X := by
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l e ih =>
    rw [chanList_append, chanList_cons, chanList_nil, gateCE_eq_regionCE_pair]
    by_cases hx : e.1.1 = x ∨ e.1.2 = x
    · refine siteTw_regionCE_subset_fix α t t' (Finset.singleton_subset_iff.2 ?_) _
      rcases hx with h | h <;> simp [h]
    · have hd : Disjoint ({x} : Finset (Fin n)) {e.1.1, e.1.2} := by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => hx (h.imp Eq.symm Eq.symm)
      have hl' : ∃ f ∈ l, f.1.1 = x ∨ f.1.2 = x := by
        obtain ⟨f, hf, hfx⟩ := hl
        rcases List.mem_append.1 hf with hf | hf
        · exact ⟨f, hf, hfx⟩
        · exact absurd (List.mem_singleton.1 hf ▸ hfx) hx
      have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t t' α hd) (chanList t t' α l X)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, ih hl']

/-- The output of a word that touches every site is fixed by the product of all single-site twirls. -/
theorem partCE_chanList_singlesP {l : List (Edge n)} (hl : ∀ x : Fin n, ∃ e ∈ l, e.1.1 = x ∨ e.1.2 = x) (X : MatA) :
    partCE t α (singlesP n) (chanList t 0 α l X) = chanList t 0 α l X := by
  unfold singlesP
  induction List.finRange n with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons, siteTw_partCE_cons, siteTw_regionCE_singleton_chanList t α l (hl x), ih]

/-- The Hilbert-Schmidt adjoint of a word of gate twirls is the reversed word. -/
theorem hsRe_chanList {t' : ℕ} (l : List (Edge n)) (X Y : Matrix (PReg n q t t' × α) (PReg n q t t' × α) ℂ) :
    Rqc.hsRe X (chanList t t' α l Y) = Rqc.hsRe (chanList t t' α l.reverse X) Y := by
  induction l generalizing Y with
  | nil => rfl
  | cons e l ih =>
    rw [chanList_cons, ih, List.reverse_cons, chanList_append, chanList_cons, chanList_nil,
      Rqc.hsRe_condExp (isCondExp_gateCE t t' α e)]

/-- A word of gate twirls is bimodular over the matrices fixed by the global twirl. -/
theorem chanList_mul_mul_of_fixed (l : List (Edge n)) {A B : MatA} (hA : haarCE t 0 α A = A)
    (hB : haarCE t 0 α B = B) (X : MatA) :
    chanList t 0 α l (A * X * B) = A * chanList t 0 α l X * B := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have hA' : gateCE t 0 α e A = A := by rw [← hA, gateCE_haarCE]
    have hB' : gateCE t 0 α e B = B := by rw [← hB, gateCE_haarCE]
    rw [chanList_cons, chanList_cons, (isCondExp_gateCE t 0 α e).map_mul_mul_of_fixed hA' hB', ih]

end StrongKDesign

end
