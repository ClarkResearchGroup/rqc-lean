import Designs.KCopies.Averages.DisjointGates
import Designs.Weak.Relative.HigherMoments.Brickwork.ChainCuts
import Designs.Weak.Relative.HigherMoments.Brickwork.ProjectionCost
import RqcLean.Matrix.Projections.CommutingFamilies

/-!
# Projections to low degree in every block of a chain

`regionLow s t B α` is the orthogonal projection to the operators of degree at most `s` in the unitaries on the region
`B`. This file studies the product `cutProj s t α S` of these projections over the blocks of a cut set `S`. For `s = 0`
it is the product of the Haar averages over the blocks; for the cuts between the gates of a brickwork layer it is the
average over this layer (`layerCE`).

## Main results

* `regionLow_of_subset`: an operator of degree at most `s` in a region has degree at most `s` in every subregion;
* `regionLow_regionLow_comm`: the projections of nested and of disjoint regions commute;
* `IsHSProjection.hsN_le_of_range`: a projection to a smaller space gives a smaller norm;
* `cutProj_eq_self_iff`: `cutProj` fixes `X` iff the projection of every block does;
* `cutProj_eq_self_of_subset`: more cuts give a larger range;
* **`cutProj_spread`**: if `cutProj s` for the cuts `S` fixes `X`, then after two more layers the operator is fixed by
  `cutProj s` for the cuts at distance at most `2` from `S`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign ChainCuts

/-! ## Norms of nested projections -/

section Order

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem _root_.Rqc.IsHSProjection.hsN_le_self (hE : Rqc.IsHSProjection E) (X : Matrix ι ι ℂ) : hsN (E X) ≤ hsN X :=
  (Rqc.hsRe_proj_self hE X).le.trans (Rqc.hsRe_proj_le hE X)

/-- If `F` fixes the range of `E`, then `‖E X‖ ≤ ‖F X‖`. -/
theorem _root_.Rqc.IsHSProjection.hsN_le_of_range (hE : Rqc.IsHSProjection E) (hF : Rqc.IsHSProjection F)
    (h : ∀ X, F (E X) = E X) (X : Matrix ι ι ℂ) : hsN (E X) ≤ hsN (F X) := by
  rw [← hF.comp_eq_of_comp_eq hE h X]
  exact hE.hsN_le_self _

omit [DecidableEq ι] in
/-- The squared norm splits into the parts in the range and in the kernel of a projection. -/
theorem _root_.Rqc.IsHSProjection.hsN_eq_add (hE : Rqc.IsHSProjection E) (X : Matrix ι ι ℂ) :
    hsN X = hsN (E X) + hsN (X - E X) := by
  have h1 : Rqc.hsRe X (X - E X) = hsN (X - E X) := Rqc.hsRe_sub_proj hE X
  have h2 : hsN (E X) = Rqc.hsRe X (E X) := Rqc.hsRe_proj_self hE X
  have h3 : hsN X = Rqc.hsRe X X := rfl
  rw [Rqc.hsRe_sub_right] at h1
  linarith only [h1, h2, h3]

end Order

variable {n q s s' t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Subregions -/

section Subregion

theorem regionRep_injective (hq : 1 ≤ q) (B : Finset (Fin n)) :
    Function.Injective (regionRep (q := q) B) := by
  intro u v h
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  have h1 := congrArg (fun U : UG (Reg n q) => (U : Matrix (Reg n q) (Reg n q) ℂ)
    (extendB B (fun _ => (⟨0, hq⟩ : Fin q)) a) (extendB B (fun _ => (⟨0, hq⟩ : Fin q)) b)) h
  simpa only [coe_regionRep, embedRegion_apply_extendB] using h1

/-- The unitaries on `S ⊆ T` as unitaries on `T`, as a homomorphism. -/
def subLocalHom (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) : UG (↥S → Fin q) →ₜ* UG (↥T → Fin q) where
  toFun := subLocalU hq h
  map_one' := regionRep_injective hq T (by rw [regionRep_subLocalU, map_one, map_one])
  map_mul' u v := regionRep_injective hq T (by rw [regionRep_subLocalU, map_mul, map_mul, regionRep_subLocalU,
    regionRep_subLocalU])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun a b => ?_) _
    simp only [subLocal, Matrix.of_apply]
    by_cases hc : ∀ k : ↥T, (k : Fin n) ∉ S → a k = b k
    · simp only [if_pos hc]
      exact continuous_subtype_val.matrix_elem _ _
    · simp only [if_neg hc]
      exact continuous_const

theorem parRepA_regionRep_subLocalHom (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) :
    ((parRepA t 0 α).comp (regionRep T)).comp (subLocalHom hq h) = (parRepA (q := q) t 0 α).comp (regionRep S) :=
  ContinuousMonoidHom.ext fun u => congrArg (parRepA t 0 α) (regionRep_subLocalU hq h u)

/-- **Low degree in a region gives low degree in every subregion.** -/
theorem regionLow_of_subset (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) (X : MatA) :
    regionLow s t S α (regionLow s t T α X) = regionLow s t T α X := by
  have h1 := Rqc.lowDegree_comp_lowDegree (s := s) (π := (parRepA (n := n) (q := q) t 0 α).comp (regionRep T))
    (subLocalHom hq h) (fun a k => a ⟨k, h k.2⟩)
    (fun a b => if ∀ k : ↥T, (k : Fin n) ∉ S → a k = b k then 1 else 0) (fun V a b => by
      change subLocal h (V : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) a b = _
      rw [subLocal, Matrix.of_apply]
      by_cases hc : ∀ k : ↥T, (k : Fin n) ∉ S → a k = b k
      · rw [if_pos hc, if_pos hc, one_mul]
      · rw [if_neg hc, if_neg hc, zero_mul]) X
  rw [parRepA_regionRep_subLocalHom hq h] at h1
  exact h1

theorem regionLow_eq_self_of_subset (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T) {X : MatA}
    (hX : regionLow s t T α X = X) : regionLow s t S α X = X := by
  rw [← hX, regionLow_of_subset hq h]

theorem regionLow_zero (B : Finset (Fin n)) (X : MatA) : regionLow 0 t B α X = regionCE t 0 α B X :=
  Rqc.lowDegree_zero _ X

theorem regionLow_eq_self_of_le (hq : 1 ≤ q) (h : s ≤ s') {B : Finset (Fin n)} {X : MatA}
    (hX : regionLow s t B α X = X) : regionLow s' t B α X = X := by
  have := nonempty_region hq B
  rw [← hX]
  exact Rqc.lowDegree_lowDegree_of_le _ h X

/-- Unitaries on disjoint regions commute in the representation on `t` copies. -/
theorem parRepA_regionRep_comm {A B : Finset (Fin n)} (h : Disjoint A B) (u : UG (↥A → Fin q)) (v : UG (↥B → Fin q)) :
    ((parRepA t 0 α).comp (regionRep A) u : MatA) * ((parRepA t 0 α).comp (regionRep B) v : MatA) =
      ((parRepA t 0 α).comp (regionRep B) v : MatA) * ((parRepA t 0 α).comp (regionRep A) u : MatA) := by
  rw [coe_parRepA_comp_regionRep, coe_parRepA_comp_regionRep, ← parRep_kron_one_mul, ← parRep_kron_one_mul,
    embedRegion_comm_of_disjoint h]

/-- The projection of `B` commutes with conjugation by a unitary on a region inside `B` or disjoint from `B`. -/
theorem regionLow_conj {A B : Finset (Fin n)} (h : A ⊆ B ∨ Disjoint A B) (u : UG (↥A → Fin q)) (X : MatA) :
    regionLow s t B α (((parRepA t 0 α).comp (regionRep A) u : MatA) * X *
        ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ) =
      ((parRepA t 0 α).comp (regionRep A) u : MatA) * regionLow s t B α X *
        ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ := by
  rcases h with h | h
  · obtain ⟨v, hv⟩ := exists_regionRep_eq_of_subset h u
    have e : (parRepA t 0 α).comp (regionRep A) u = (parRepA t 0 α).comp (regionRep B) v :=
      congrArg (parRepA t 0 α) hv.symm
    rw [e]
    exact Rqc.lowDegree_conj _ v X
  · have h1 := Rqc.map_lowDegree (s := s) (π := (parRepA t 0 α).comp (regionRep B))
      (σ := (parRepA t 0 α).comp (regionRep B))
      (sandwichMap ((parRepA t 0 α).comp (regionRep A) u : MatA) ((parRepA t 0 α).comp (regionRep A) u : MatA)ᴴ)
      (fun v Y => sandwichMap_conj (Subtype.property _) (parRepA_regionRep_comm h u v).symm
        (Rqc.mul_conjTranspose_comm_of_comm (Subtype.property _) (parRepA_regionRep_comm h u v)) Y) X
    rw [sandwichMap_apply, sandwichMap_apply] at h1
    exact h1.symm

/-- **The projections of nested or disjoint regions commute.** -/
theorem regionLow_regionLow_comm {A B : Finset (Fin n)} (h : A ⊆ B ∨ Disjoint A B) (X : MatA) :
    regionLow s t B α (regionLow s' t A α X) = regionLow s' t A α (regionLow s t B α X) :=
  Rqc.map_lowDegree (π := (parRepA t 0 α).comp (regionRep A)) (σ := (parRepA t 0 α).comp (regionRep A))
    (regionLow s t B α) (fun u Y => regionLow_conj h u Y) X

end Subregion

/-! ## Products over the blocks of a cut set -/

variable (s t α) in
/-- The product of the projections to degree at most `s` over the blocks of the cut set `S`. -/
def cutProj (S : Set ℕ) : MatA →ₗ[ℂ] MatA := Matrix.listComp (fun B => regionLow s t B α) (blocksOf n S)

variable (n q t α) in
/-- The average over all cells of layer `p`: over its gates, and over the single sites that are in no gate. -/
def layerCE (p : ℕ) : MatA →ₗ[ℂ] MatA := cutProj 0 t α (cellCuts p)

variable {S T : Set ℕ}

theorem regionLow_blocksOf_comm (S : Set ℕ) : ∀ A ∈ blocksOf n S, ∀ B ∈ blocksOf n S, ∀ X : MatA,
    regionLow s t A α (regionLow s t B α X) = regionLow s t B α (regionLow s t A α X) := by
  intro A hA B hB X
  obtain ⟨x, rfl⟩ := mem_blocksOf.1 hA
  obtain ⟨y, rfl⟩ := mem_blocksOf.1 hB
  rcases blockAt_eq_or_disjoint S x y with h | h
  · rw [h]
  · exact regionLow_regionLow_comm (Or.inr h.symm) X

theorem isHSProjection_cutProj (S : Set ℕ) : Rqc.IsHSProjection (cutProj (n := n) (q := q) s t α S) :=
  Matrix.isHSProjection_listComp (fun _ _ => isHSProjection_regionLow) (regionLow_blocksOf_comm S)

theorem cutProj_eq_self_iff {X : MatA} : cutProj s t α S X = X ↔ ∀ x, regionLow s t (blockAt S x) α X = X := by
  rw [cutProj, Matrix.listComp_eq_self_iff (fun _ _ => isHSProjection_regionLow) (regionLow_blocksOf_comm S)]
  exact ⟨fun h x => h _ (blockAt_mem_blocksOf S x), fun h B hB => by
    obtain ⟨x, rfl⟩ := mem_blocksOf.1 hB
    exact h x⟩

/-- `cutProj` commutes with the projection of a region that contains or avoids every block. -/
theorem regionLow_cutProj_comm {B : Finset (Fin n)} (h : ∀ x, blockAt S x ⊆ B ∨ Disjoint (blockAt S x) B) (X : MatA) :
    regionLow s t B α (cutProj s' t α S X) = cutProj s' t α S (regionLow s t B α X) :=
  Matrix.comm_listComp (F := regionLow s t B α) (fun A hA Y => by
    obtain ⟨x, rfl⟩ := mem_blocksOf.1 hA
    exact regionLow_regionLow_comm (h x) Y) X

/-- The products for nested cut sets commute. -/
theorem cutProj_comm (h : ∀ c ∈ S, c < n → c ∈ T) (X : MatA) :
    cutProj s t α S (cutProj s' t α T X) = cutProj s' t α T (cutProj s t α S X) :=
  (Matrix.comm_listComp (F := cutProj s' t α T) (fun B hB Y => by
    obtain ⟨y, rfl⟩ := mem_blocksOf.1 hB
    exact (regionLow_cutProj_comm (fun x => blockAt_subset_or_disjoint h x y) Y).symm) X).symm

/-- **More cuts give a larger range.** -/
theorem cutProj_eq_self_of_subset (hq : 1 ≤ q) (h : ∀ c ∈ S, c < n → c ∈ T) {X : MatA}
    (hX : cutProj s t α S X = X) : cutProj s t α T X = X :=
  cutProj_eq_self_iff.2 fun x =>
    regionLow_eq_self_of_subset hq (blockAt_mono h x) (cutProj_eq_self_iff.1 hX x)

/-- A larger degree gives a larger range. -/
theorem cutProj_eq_self_of_le (hq : 1 ≤ q) (h : s ≤ s') {X : MatA} (hX : cutProj s t α S X = X) :
    cutProj s' t α S X = X :=
  cutProj_eq_self_iff.2 fun x => regionLow_eq_self_of_le hq h (cutProj_eq_self_iff.1 hX x)

theorem hsN_cutProj_le_of_subset (hq : 1 ≤ q) (h : ∀ c ∈ S, c < n → c ∈ T) (X : MatA) :
    hsN (cutProj s t α S X) ≤ hsN (cutProj s t α T X) :=
  (isHSProjection_cutProj S).hsN_le_of_range (isHSProjection_cutProj T)
    (fun Y => cutProj_eq_self_of_subset hq h ((isHSProjection_cutProj S).idem Y)) X

/-- Without cuts and for degree `0` the product is the Haar average over all sites. -/
theorem hsN_cutProj_zero_empty_le (X : MatA) (hn : 1 ≤ n) :
    cutProj 0 t α (∅ : Set ℕ) X = regionCE t 0 α Finset.univ X := by
  have h1 : ∀ B : Finset (Fin n), B ∈ blocksOf n ∅ ↔ B ∈ [Finset.univ] := fun B => by
    rw [mem_blocksOf, List.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ => by rw [← hx, blockAt_empty], fun h => ⟨⟨0, hn⟩, by rw [h, blockAt_empty]⟩⟩
  rw [cutProj, Matrix.listComp_eq_of_mem_iff (fun _ _ => isHSProjection_regionLow) (regionLow_blocksOf_comm ∅) h1,
    Matrix.listComp_cons]
  exact regionLow_zero _ X

/-! ## One more layer -/

/-- An operator in the range of a layer is fixed by the projections inside its cells. -/
theorem regionLow_layerCE (hq : 1 ≤ q) {p : ℕ} {B : Finset (Fin n)} {x : Fin n} (hB : B ⊆ blockAt (cellCuts p) x)
    (X : MatA) : regionLow s t B α (layerCE n q t α p X) = layerCE n q t α p X :=
  regionLow_eq_self_of_le hq (Nat.zero_le s) (regionLow_eq_self_of_subset hq hB
    (cutProj_eq_self_iff.1 ((isHSProjection_cutProj (cellCuts p)).idem X) x))

open Classical in
/-- **Two more layers spread the cuts by at most `2`.** -/
theorem cutProj_spread (hq : 1 ≤ q) {p p' : ℕ} (hpp : p + p' = 1) {X : MatA}
    (hX : cutProj s t α (S ∩ cellCuts p) X = X) :
    cutProj s t α (spread S ∩ cellCuts p) (layerCE n q t α p (layerCE n q t α p' X)) =
      layerCE n q t α p (layerCE n q t α p' X) := by
  refine cutProj_eq_self_iff.2 fun x => ?_
  rcases blockAt_spread hpp S x with h | h
  · exact regionLow_layerCE hq h _
  · -- the union of the cells of the other layer that meet the block
    let B : Finset (Fin n) := Finset.univ.filter fun z =>
      ∃ y ∈ blockAt (spread S ∩ cellCuts p) x, z ∈ blockAt (cellCuts p') y
    have hmem : ∀ z, z ∈ B ↔ ∃ y ∈ blockAt (spread S ∩ cellCuts p) x, z ∈ blockAt (cellCuts p') y := fun z => by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : B ⊆ blockAt (S ∩ cellCuts p) x := fun z hz => by
      obtain ⟨y, hy, hzy⟩ := (hmem z).1 hz
      exact h y hy hzy
    have h2 : blockAt (spread S ∩ cellCuts p) x ⊆ B := fun y hy => (hmem y).2 ⟨y, hy, self_mem_blockAt _ y⟩
    have h3 : ∀ w, blockAt (cellCuts p') w ⊆ B ∨ Disjoint (blockAt (cellCuts p') w) B := fun w => by
      rw [or_iff_not_imp_right, Finset.not_disjoint_iff]
      rintro ⟨z, hz, hzB⟩
      obtain ⟨y, hy, hzy⟩ := (hmem z).1 hzB
      intro v hv
      refine (hmem v).2 ⟨y, hy, ?_⟩
      rw [← blockAt_eq_of_mem hzy, blockAt_eq_of_mem hz]
      exact hv
    have h4 : regionLow s t B α (layerCE n q t α p' X) = layerCE n q t α p' X := by
      rw [layerCE, regionLow_cutProj_comm h3, regionLow_eq_self_of_subset hq h1 (cutProj_eq_self_iff.1 hX x)]
    have h5 := regionLow_eq_self_of_subset hq h2 h4
    rw [layerCE, regionLow_cutProj_comm fun w => blockAt_subset_or_disjoint (fun c hc _ => hc.2) w x]
    exact congrArg _ h5

/-- Before the two layers it is enough to keep the part that is fixed for the spread cuts. -/
theorem cutProj_layers (hq : 1 ≤ q) {p p' : ℕ} (hpp : p + p' = 1) (X : MatA) :
    cutProj s t α (S ∩ cellCuts p) (layerCE n q t α p' (layerCE n q t α p X)) =
      cutProj s t α (S ∩ cellCuts p) (layerCE n q t α p' (layerCE n q t α p
        (cutProj s t α (spread S ∩ cellCuts p) X))) := by
  have hE := isHSProjection_cutProj (n := n) (q := q) (s := s) (t := t) (α := α) (S ∩ cellCuts p)
  have hL := isHSProjection_cutProj (n := n) (q := q) (s := 0) (t := t) (α := α) (cellCuts p)
  have hL' := isHSProjection_cutProj (n := n) (q := q) (s := 0) (t := t) (α := α) (cellCuts p')
  have hF := isHSProjection_cutProj (n := n) (q := q) (s := s) (t := t) (α := α) (spread S ∩ cellCuts p)
  refine Rqc.eq_of_trace_conjTranspose_mul fun A => ?_
  have h1 := cutProj_spread hq hpp (hE.idem A)
  rw [layerCE, layerCE, ← hE.trace_symm, ← hE.trace_symm, ← hL'.trace_symm, ← hL'.trace_symm, ← hL.trace_symm,
    ← hL.trace_symm, ← hF.trace_symm]
  rw [layerCE, layerCE] at h1
  rw [h1]

end StrongKDesign

end
