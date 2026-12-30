import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.Transfer

/-!
# Two regions with a large common part

Part D of the plan, Lemma 4. Let `R` and `S` be sets of sites whose common part has a large dimension `q^|R ∩ S|`
compared with a power of the degree `d`. On operators of degree at most `d` on `R ∪ S`, the Casimir operators of `R` and
`S` almost commute, and that of `R ∪ S` is at most their sum, up to small errors.

* **`regionV_union_le`**: the error is `8 d² / q^|R ∩ S|`;
* **`norm_commutator_regionV_le`**: the error is `40 d⁴ / q^|R ∩ S|`.

**Proof idea.** For `d` copies of the sites in `R ∪ S` these are `re_inner_normCas_union_le` and
`norm_commutator_normCas_le` (`RqcLean/Haar/Weingarten/TwoRegions.lean`). The bounds for operators of degree at most `d`
follow by `re_inner_le_of_coefMap` and `norm_apply_le_of_coefMap`.
-/

open Matrix
open scoped InnerProductSpace Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM splitReg SiteReg CompReg Intertwines)

variable {n q t d : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-! ## Three disjoint sets of sites -/

section Parts

variable {A D B : Finset (Fin n)} (hA : Disjoint A (D ∪ B)) (hDB : Disjoint D B)

/-- The configurations on `A ∪ (D ∪ B)` as triples. -/
def tripleReg (q : ℕ) : SiteReg (A ∪ (D ∪ B)) q ≃ (SiteReg A q × (SiteReg D q × SiteReg B q)) × Unit :=
  (unionReg hA q).trans (((Equiv.refl _).prodCongr (unionReg hDB q)).trans (Equiv.prodPUnit _).symm)

variable (q t α) in
/-- The Casimir operator of the union of the three sets. -/
theorem regionV_eq_tripleReg :
    regionV q t α (A ∪ (D ∪ B)) =
      (refAction n q t α).V (nestEquiv (splitReg (A ∪ (D ∪ B)) q) (tripleReg hA hDB q)) := by
  refine LieAction.V_congr _ ((unionReg hA q).trans ((Equiv.refl _).prodCongr (unionReg hDB q))) fun M => ?_
  refine embFst_submatrix_eq _ (fun x => rfl) (fun x y => ?_) M
  constructor
  · intro h
    exact Prod.ext rfl h
  · intro h
    exact congrArg (fun z : Unit × CompReg (A ∪ (D ∪ B)) q => z.2) h

variable (q t α) in
/-- The Casimir operator of the union of the first two sets. -/
theorem regionV_eq_tripleReg_left (hAD : Disjoint A D) :
    regionV q t α (A ∪ D) = (refAction n q t α).V
      (nestEquiv (splitReg (A ∪ (D ∪ B)) q) (nestEquiv (tripleReg hA hDB q) (Equiv.prodAssoc _ _ _).symm)) := by
  refine LieAction.V_congr _ (unionReg hAD q) fun M => embFst_submatrix_eq _ (fun x => rfl) (fun x y => ?_) M
  rw [Rqc.splitReg_snd_eq_iff]
  constructor
  · intro h
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (funext fun i => ?_)
    · refine h i.1 fun hi => ?_
      rcases Finset.mem_union.1 hi with hi | hi
      · exact Finset.disjoint_left.1 hA hi (Finset.mem_union_right _ i.2)
      · exact Finset.disjoint_left.1 hDB hi i.2
    · refine h i.1 fun hi => i.2 ?_
      rcases Finset.mem_union.1 hi with hi | hi
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hi)
  · intro h i hi
    by_cases hiB : i ∈ B
    · exact congrFun (congrArg (fun z : (SiteReg B q × Unit) × CompReg (A ∪ (D ∪ B)) q => z.1.1) h) ⟨i, hiB⟩
    · refine congrFun (congrArg (fun z : (SiteReg B q × Unit) × CompReg (A ∪ (D ∪ B)) q => z.2) h) ⟨i, fun hi' => ?_⟩
      rcases Finset.mem_union.1 hi' with h1 | h1
      · exact hi (Finset.mem_union_left _ h1)
      · rcases Finset.mem_union.1 h1 with h2 | h2
        · exact hi (Finset.mem_union_right _ h2)
        · exact hiB h2

/-- A matrix on the union of the last two sets, in the splitting for the union of all three. -/
theorem embFst_splitReg_tripleReg_right
    (M : Matrix (SiteReg D q × SiteReg B q) (SiteReg D q × SiteReg B q) ℂ) :
    embFst (splitReg (D ∪ B) q) (M.submatrix (unionReg hDB q) (unionReg hDB q)) =
      embFst (nestEquiv (splitReg (A ∪ (D ∪ B)) q) (nestEquiv (tripleReg hA hDB q) (Equiv.prodComm _ _))) M := by
  refine embFst_submatrix_eq _ (fun x => rfl) (fun x y => ?_) M
  rw [Rqc.splitReg_snd_eq_iff]
  constructor
  · intro h
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (funext fun i => ?_)
    · exact h i.1 fun hi => Finset.disjoint_left.1 hA i.2 hi
    · exact h i.1 fun hi => i.2 (Finset.mem_union_right _ hi)
  · intro h i hi
    by_cases hiA : i ∈ A
    · exact congrFun (congrArg (fun z : (SiteReg A q × Unit) × CompReg (A ∪ (D ∪ B)) q => z.1.1) h) ⟨i, hiA⟩
    · refine congrFun (congrArg (fun z : (SiteReg A q × Unit) × CompReg (A ∪ (D ∪ B)) q => z.2) h) ⟨i, fun hi' => ?_⟩
      rcases Finset.mem_union.1 hi' with h1 | h1
      · exact hiA h1
      · exact hi h1

variable (q t α) in
/-- The Casimir operator of the union of the last two sets. -/
theorem regionV_eq_tripleReg_right :
    regionV q t α (D ∪ B) = (refAction n q t α).V
      (nestEquiv (splitReg (A ∪ (D ∪ B)) q) (nestEquiv (tripleReg hA hDB q) (Equiv.prodComm _ _))) :=
  LieAction.V_congr _ (unionReg hDB q) (embFst_splitReg_tripleReg_right hA hDB)

end Parts

/-- Two sets of sites are made of three disjoint parts. -/
theorem exists_three_parts (R S : Finset (Fin n)) : ∃ A D B : Finset (Fin n), Disjoint A (D ∪ B) ∧ Disjoint D B ∧
    Disjoint A D ∧ R = A ∪ D ∧ S = D ∪ B ∧ R ∩ S = D ∧ R ∪ S = A ∪ (D ∪ B) := by
  refine ⟨R \ S, R ∩ S, S \ R, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx hx'
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    tauto
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto

/-! ## The two bounds -/

/-- **The Casimir operator of the union is almost bounded by the sum**, on operators of degree at most `d`. -/
theorem regionV_union_le (hq : 1 ≤ q) (R S : Finset (Fin n)) {x : OpSpace n q t α}
    (hx : hsCLM (regionLow d t (R ∪ S) α) x = x) :
    (⟪x, regionV q t α (R ∪ S) x⟫_ℂ).re ≤ (⟪x, regionV q t α R x⟫_ℂ).re + (⟪x, regionV q t α S x⟫_ℂ).re +
      8 * (d : ℝ) ^ 2 / (q : ℝ) ^ (R ∩ S).card * ‖x‖ ^ 2 := by
  obtain ⟨A, D, B, hA, hDB, hAD, hR, hS, hI, hU⟩ := exists_three_parts R S
  rw [hI, hU]
  rw [hU] at hx
  have := nonempty_region hq A
  have := nonempty_region hq D
  have := nonempty_region hq B
  have hsub1 : A ∪ D ⊆ A ∪ (D ∪ B) := by
    rw [← Finset.union_assoc]
    exact Finset.subset_union_left
  have hsub2 : D ∪ B ⊆ A ∪ (D ∪ B) := Finset.subset_union_right
  obtain ⟨f, hf⟩ : ∃ f, f = tripleReg hA hDB q := ⟨_, rfl⟩
  have h1 := re_inner_le_of_coefMap (W := A ∪ (D ∪ B)) (d := d)
    (K := regionV q t α (A ∪ (D ∪ B)) - (regionV q t α (A ∪ D) + regionV q t α (D ∪ B)))
    (K' := normCas d f - (normCas d (nestEquiv f (Equiv.prodAssoc _ _ _).symm) +
      normCas d (nestEquiv f (Equiv.prodComm _ _))))
    ((isSelfAdjoint_regionV _).sub ((isSelfAdjoint_regionV _).add (isSelfAdjoint_regionV _)))
    ((commute_regionV_regionLow_of_subset (Finset.Subset.refl _)).sub_left
      ((commute_regionV_regionLow_of_subset hsub1).add_left (commute_regionV_regionLow_of_subset hsub2)))
    (fun p M a b => by
      rw [hf]
      exact (intertwines_regionV p M a b _ (regionV_eq_tripleReg q t α hA hDB)).sub
        ((intertwines_regionV p M a b _ (regionV_eq_tripleReg_left q t α hA hDB hAD)).add
          (intertwines_regionV p M a b _ (regionV_eq_tripleReg_right q t α hA hDB))))
    (re_inner_normCas_union_le (embFst_kronecker_nestEquiv_prodAssoc f) (embFst_kronecker_nestEquiv _)
      (embFst_kronecker_nestEquiv f)) hx
  have hcard : (Fintype.card (SiteReg D q) : ℝ) = (q : ℝ) ^ D.card := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  rw [hcard, _root_.sub_apply, _root_.add_apply, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re] at h1
  rw [hR, hS]
  linarith only [h1]

/-- **The Casimir operators of two regions with a large common part almost commute**, on operators of degree at most
`d`. -/
theorem norm_commutator_regionV_le (hq : 1 ≤ q) (R S : Finset (Fin n)) {x : OpSpace n q t α}
    (hx : hsCLM (regionLow d t (R ∪ S) α) x = x) :
    ‖(regionV q t α R * regionV q t α S - regionV q t α S * regionV q t α R) x‖ ≤
      40 * (d : ℝ) ^ 4 / (q : ℝ) ^ (R ∩ S).card * ‖x‖ := by
  obtain ⟨A, D, B, hA, hDB, hAD, hR, hS, hI, hU⟩ := exists_three_parts R S
  rw [hI]
  rw [hU] at hx
  have := nonempty_region hq A
  have := nonempty_region hq D
  have := nonempty_region hq B
  have hsub1 : A ∪ D ⊆ A ∪ (D ∪ B) := by
    rw [← Finset.union_assoc]
    exact Finset.subset_union_left
  have hsub2 : D ∪ B ⊆ A ∪ (D ∪ B) := Finset.subset_union_right
  obtain ⟨f, hf⟩ : ∃ f, f = tripleReg hA hDB q := ⟨_, rfl⟩
  have hc1 := commute_regionV_regionLow_of_subset (q := q) (t := t) (α := α) (d := d) hsub1
  have hc2 := commute_regionV_regionLow_of_subset (q := q) (t := t) (α := α) (d := d) hsub2
  have hi1 : ∀ p M a b, Intertwines (coefMap (t := t) (α := α) (A ∪ (D ∪ B)) d p M a b) (regionV q t α (A ∪ D))
      (normCas d (nestEquiv f (Equiv.prodAssoc _ _ _).symm)) := fun p M a b => by
    rw [hf]
    exact intertwines_regionV p M a b _ (regionV_eq_tripleReg_left q t α hA hDB hAD)
  have hi2 : ∀ p M a b, Intertwines (coefMap (t := t) (α := α) (A ∪ (D ∪ B)) d p M a b) (regionV q t α (D ∪ B))
      (normCas d (nestEquiv f (Equiv.prodComm _ _))) := fun p M a b => by
    rw [hf]
    exact intertwines_regionV p M a b _ (regionV_eq_tripleReg_right q t α hA hDB)
  have h1 := norm_apply_le_of_coefMap (W := A ∪ (D ∪ B)) (d := d)
    (K := regionV q t α (A ∪ D) * regionV q t α (D ∪ B) - regionV q t α (D ∪ B) * regionV q t α (A ∪ D))
    (K' := normCas d (nestEquiv f (Equiv.prodAssoc _ _ _).symm) * normCas d (nestEquiv f (Equiv.prodComm _ _)) -
      normCas d (nestEquiv f (Equiv.prodComm _ _)) * normCas d (nestEquiv f (Equiv.prodAssoc _ _ _).symm))
    ((hc1.mul_left hc2).sub_left (hc2.mul_left hc1))
    (fun p M a b => ((hi1 p M a b).mul (hi2 p M a b)).sub ((hi2 p M a b).mul (hi1 p M a b)))
    (fun p M a b => by
      rw [star_sub, star_sub, star_mul, star_mul, star_mul, star_mul, (isSelfAdjoint_regionV (A ∪ D)).star_eq,
        (isSelfAdjoint_regionV (D ∪ B)).star_eq, (isSelfAdjoint_normCas _).star_eq, (isSelfAdjoint_normCas _).star_eq]
      exact ((hi2 p M a b).mul (hi1 p M a b)).sub ((hi1 p M a b).mul (hi2 p M a b)))
    (norm_commutator_normCas_le (embFst_kronecker_nestEquiv_prodAssoc f) (embFst_kronecker_nestEquiv _)
      (embFst_kronecker_nestEquiv f)) hx
  have hcard : (Fintype.card (SiteReg D q) : ℝ) = (q : ℝ) ^ D.card := by rw [Rqc.card_SiteReg, Nat.cast_pow]
  rw [hcard] at h1
  rw [hR, hS]
  exact h1

end StrongKDesign

end
