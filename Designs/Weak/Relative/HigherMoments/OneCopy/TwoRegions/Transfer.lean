import Designs.Weak.Relative.HigherMoments.OneCopy.RegionCasimir
import RqcLean.Haar.Weingarten.SmallRotationCopies
import RqcLean.Haar.Weingarten.TwoRegions
import RqcLean.Matrix.Projections.Transfer

/-!
# Operators of low degree on a region, seen on few copies

Let `W` be a set of sites and `d` a natural number. The operators on `t` copies and a reference that have degree at most
`d` on `W` are determined by their coefficient operators, which act on `d` copies of the sites in `W`. The coefficient
maps intertwine the action of the unitaries on `W`. So a norm bound for `d` copies of `W` holds for all operators of
degree at most `d` on `W`, for every `t` and every reference.

## Main definitions and results

* `lowSpace q t α W d`: the operators of degree at most `d` on `W`; `coefMap W d p A a b`: the coefficient maps.
* `exists_coefMap_ne_zero`; `intertwines_rho`, `intertwines_R`, `intertwines_regionV`: these maps separate the operators
  of low degree and intertwine the actions.
* **`norm_apply_le_of_coefMap`**, **`re_inner_le_of_coefMap`**: the bounds for `d` copies hold on `lowSpace`.
-/

open Matrix
open scoped InnerProductSpace Kronecker

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM vecE splitReg SiteReg Intertwines)

variable {n q t d : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The Hilbert space of the operators on `d` copies of the sites in `W`. -/
abbrev CopySpace (W : Finset (Fin n)) (q d : ℕ) : Type :=
  EuclideanSpace ℂ ((Fin d → SiteReg W q) × (Fin d → SiteReg W q))

variable (q t α) in
/-- The operators of degree at most `d` on `W`. -/
def lowSpace (W : Finset (Fin n)) (d : ℕ) : Submodule ℂ (OpSpace n q t α) :=
  LinearMap.ker ((hsCLM (regionLow d t W α) - 1 : OpSpace n q t α →L[ℂ] OpSpace n q t α) :
    OpSpace n q t α →ₗ[ℂ] OpSpace n q t α)

theorem mem_lowSpace {W : Finset (Fin n)} {x : OpSpace n q t α} :
    x ∈ lowSpace q t α W d ↔ hsCLM (regionLow d t W α) x = x := by
  rw [lowSpace, LinearMap.mem_ker]
  exact sub_eq_zero

/-- An operator that commutes with the projection to low degree preserves `lowSpace`. -/
theorem apply_mem_lowSpace {W : Finset (Fin n)} {K : OpSpace n q t α →L[ℂ] OpSpace n q t α}
    (hK : Commute K (hsCLM (regionLow d t W α))) {x : OpSpace n q t α} (hx : x ∈ lowSpace q t α W d) :
    K x ∈ lowSpace q t α W d := by
  rw [mem_lowSpace] at hx ⊢
  have h1 : K (hsCLM (regionLow d t W α) x) = hsCLM (regionLow d t W α) (K x) := DFunLike.congr_fun hK.eq x
  rw [← h1, hx]

/-- The coefficient operators on `d` copies of `W`: matrix elements of the block `(a, b)` of the reference. -/
def coefMap (W : Finset (Fin n)) (d : ℕ) (p : (Fin d → SiteReg W q) × (Fin d → SiteReg W q))
    (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) (a b : α) : OpSpace n q t α →ₗ[ℂ] CopySpace W q d :=
  vecE.toLinearMap ∘ₗ coeffCoefL (embTpowRep t (splitReg W q)) p A ∘ₗ copiesBlock t a b ∘ₗ vecE.symm.toLinearMap

theorem coefMap_vecE (W : Finset (Fin n)) (p : (Fin d → SiteReg W q) × (Fin d → SiteReg W q))
    (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) (a b : α)
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    coefMap W d p A a b (vecE X) = vecE (coeffCoefL (embTpowRep t (splitReg W q)) p A (copiesBlock t a b X)) := rfl

/-- **The coefficient maps separate the operators of low degree.** -/
theorem exists_coefMap_ne_zero {W : Finset (Fin n)} {x : OpSpace n q t α} (hx : x ∈ lowSpace q t α W d) (hx0 : x ≠ 0) :
    ∃ p A a b, coefMap (t := t) (α := α) W d p A a b x ≠ 0 := by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective x
  rw [mem_lowSpace, Rqc.hsCLM_vecE] at hx
  have hX : regionLow d t W α X = X := vecE.injective hx
  obtain ⟨a, b, hab⟩ : ∃ a b, copiesBlock t a b X ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hx0 ?_
    rw [show X = 0 from eq_of_copiesBlock fun a b => by rw [hne, map_zero], map_zero]
  obtain ⟨p, A, h⟩ := exists_coeffCoefL_ne_zero (embTpowRep t (splitReg W q)) hab
    (by rw [← copiesBlock_regionLow, hX])
  refine ⟨p, A, a, b, fun h0 => h (vecE.injective ?_)⟩
  rw [map_zero]
  exact h0

section Intertwine

variable {W : Finset (Fin n)} (p : (Fin d → SiteReg W q) × (Fin d → SiteReg W q))
  (A : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) (a b : α)

/-- The coefficient maps intertwine the infinitesimal actions of the matrices on `W`. -/
theorem intertwines_rho (M : Matrix (SiteReg W q) (SiteReg W q) ℂ) :
    Intertwines (coefMap (t := t) W d p A a b) ((refAction n q t α).rho (embFst (splitReg W q) M))
      (hsCLM (lieCommL d M)) := fun x => by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective x
  let e' : SiteReg W q ≃ SiteReg W q × Unit := (Equiv.prodPUnit (SiteReg W q)).symm
  have he' : ∀ M : Matrix (SiteReg W q) (SiteReg W q) ℂ, embFst e' M = M := fun M => by
    ext a b
    simp [embFst_apply, e']
  have h1 := lieCommL_of_intertwine (splitReg W q) e' (coeffCoefL (embTpowRep t (splitReg W q)) p A)
    (fun u Y => by
      rw [he', ← coe_embTpowRep]
      exact coeffMat_coefL_conj (embTpowRep t (splitReg W q)) p A u Y) M (copiesBlock t a b X)
  rw [he'] at h1
  rw [refAction_rho, Rqc.hsCLM_vecE, coefMap_vecE, coefMap_vecE, Rqc.hsCLM_vecE, copiesBlock_copyComm, h1]

/-- The coefficient maps intertwine the actions of the unitaries on `W`. -/
theorem intertwines_R (u : UG (↥W → Fin q)) :
    Intertwines (coefMap (t := t) W d p A a b)
      ((refAction n q t α).R (embFstU (splitReg W q) u) : OpSpace n q t α →L[ℂ] OpSpace n q t α)
      (hsCLM (mulConjL (Rqc.tpowι d (u : Matrix (SiteReg W q) (SiteReg W q) ℂ)))) := fun x => by
  obtain ⟨X, rfl⟩ := (vecE (ι := PReg n q t 0 × α)).surjective x
  have h1 : copiesBlock t a b (((parRepA t 0 α).comp (regionRep W) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) *
      X * ((parRepA t 0 α).comp (regionRep W) u : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)ᴴ) =
      (embTpowRep t (splitReg W q) u : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ) * copiesBlock t a b X *
        (embTpowRep t (splitReg W q) u : Matrix (Fin t → Reg n q) (Fin t → Reg n q) ℂ)ᴴ := by
    rw [coe_embTpowRep, ← embedRegion_eq_embFst_splitReg]
    exact copiesBlock_mulConjL a b (regionRep W u) X
  rw [refAction_R_vecE, coefMap_vecE, coefMap_vecE, h1, Rqc.hsCLM_vecE, mulConjL_apply]
  exact congrArg vecE (coeffMat_coefL_conj (embTpowRep t (splitReg W q)) p A u (copiesBlock t a b X))

/-- The coefficient maps intertwine the Casimir operators of the regions inside `W`. The region is given by a
splitting `f` of the configurations on `W`. -/
theorem intertwines_regionV {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (f : SiteReg W q ≃ κ × σ) {R : Finset (Fin n)}
    (hR : regionV q t α R = (refAction n q t α).V (nestEquiv (splitReg W q) f)) :
    Intertwines (coefMap (t := t) W d p A a b) (regionV q t α R) (normCas d f) := by
  have h1 : regionV q t α R = ((Fintype.card κ : ℂ)⁻¹) • ∑ i : κ, ∑ j : κ,
      (refAction n q t α).rho (embFst (splitReg W q) (embFst f (Matrix.single i j 1))) *
        (refAction n q t α).rho (embFst (splitReg W q) (embFst f (Matrix.single j i 1))) := by
    rw [hR, LieAction.V, LieAction.casOn_eq_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    simp only [embFst_embFst]
  have h2 : normCas d f = ((Fintype.card κ : ℂ)⁻¹) • ∑ i : κ, ∑ j : κ,
      hsCLM (lieCommL d (embFst f (Matrix.single i j 1))) * hsCLM (lieCommL d (embFst f (Matrix.single j i 1))) := by
    rw [normCas]
    congr 1
    refine Rqc.clm_ext_vecE fun X => ?_
    simp only [Rqc.hsCLM_vecE, regionCas_apply, map_sum, _root_.sum_apply, mul_apply_eq_comp]
  rw [h1, h2]
  exact Intertwines.smul (Intertwines.sum _ fun i _ => Intertwines.sum _ fun j _ =>
    (intertwines_rho p A a b _).mul (intertwines_rho p A a b _)) _

end Intertwine

/-! ## The projection to low degree commutes with the action on the region -/

/-- The infinitesimal action of the matrices on `W` commutes with the projection to low degree on `W`. -/
theorem commute_rho_regionLow (W : Finset (Fin n)) (M : Matrix (SiteReg W q) (SiteReg W q) ℂ) :
    Commute ((refAction n q t α).rho (embFst (splitReg W q) M)) (hsCLM (regionLow d t W α)) := by
  refine Rqc.clm_ext_vecE fun X => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, refAction_rho, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE, Rqc.hsCLM_vecE,
    Rqc.hsCLM_vecE]
  refine congrArg vecE (eq_of_copiesBlock fun a b => ?_)
  rw [copiesBlock_copyComm, copiesBlock_regionLow, copiesBlock_regionLow, copiesBlock_copyComm]
  exact (lieCommL_of_intertwine (splitReg W q) (splitReg W q) (Rqc.lowDegree d (embTpowRep t (splitReg W q)))
    (fun u Y => by
      rw [← coe_embTpowRep]
      exact Rqc.lowDegree_conj _ u Y) M (copiesBlock t a b X)).symm

/-- The unitaries on `W` commute with the projection to low degree on `W`. -/
theorem commute_R_regionLow (W : Finset (Fin n)) (u : UG (↥W → Fin q)) :
    Commute ((refAction n q t α).R (embFstU (splitReg W q) u) : OpSpace n q t α →L[ℂ] OpSpace n q t α)
      (hsCLM (regionLow d t W α)) := by
  refine Rqc.clm_ext_vecE fun X => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Rqc.hsCLM_vecE, refAction_R_vecE, refAction_R_vecE, Rqc.hsCLM_vecE]
  exact congrArg vecE (Rqc.lowDegree_conj ((parRepA t 0 α).comp (regionRep W)) u X).symm

/-- The Casimir operator of a region inside `W` commutes with the projection to low degree on `W`. -/
theorem commute_regionV_regionLow_of_subset {R W : Finset (Fin n)} (h : R ⊆ W) :
    Commute (regionV q t α R) (hsCLM (regionLow d t W α)) := by
  refine (commute_regionV_of_forall fun M => ?_).symm
  obtain ⟨N, hN⟩ := exists_embFst_splitReg_of_subset h M
  rw [← hN]
  exact (commute_rho_regionLow W N).symm

/-! ## Transfer of bounds -/

/-- **Norms.** If `K` commutes with the projection to degree at most `d` on `W`, and all coefficient maps intertwine it
and its adjoint with `K'` and its adjoint, then `‖K x‖ ≤ ‖K'‖ ‖x‖` for `x` of degree at most `d` on `W`. -/
theorem norm_apply_le_of_coefMap {W : Finset (Fin n)} {K : OpSpace n q t α →L[ℂ] OpSpace n q t α}
    {K' : CopySpace W q d →L[ℂ] CopySpace W q d} (hK : Commute K (hsCLM (regionLow d t W α)))
    (h : ∀ p A a b, Intertwines (coefMap (t := t) (α := α) W d p A a b) K K')
    (h' : ∀ p A a b, Intertwines (coefMap (t := t) (α := α) W d p A a b) (star K) (star K')) {β : ℝ} (hβ : ‖K'‖ ≤ β)
    {x : OpSpace n q t α} (hx : hsCLM (regionLow d t W α) x = x) : ‖K x‖ ≤ β * ‖x‖ := by
  have hP : star (hsCLM (regionLow (q := q) d t W α)) = hsCLM (regionLow d t W α) :=
    (Rqc.IsHSProjection.isStarProjection_hsCLM isHSProjection_regionLow).isSelfAdjoint.star_eq
  have hK' : Commute (star K) (hsCLM (regionLow d t W α)) := by
    have h1 := congrArg star hK.eq
    rw [star_mul, star_mul, hP] at h1
    exact h1.symm
  refine Rqc.norm_apply_le_of_intertwines (S := lowSpace q t α W d) (K' := K') (fun y hy => apply_mem_lowSpace hK hy)
    (fun y hy => apply_mem_lowSpace hK' hy) hβ (fun y hy hy0 => ?_) (mem_lowSpace.2 hx)
  obtain ⟨p, A, a, b, h1⟩ := exists_coefMap_ne_zero hy hy0
  exact ⟨_, h1, h p A a b, h' p A a b⟩

/-- **Quadratic forms.** The same for the quadratic form of a self-adjoint operator. -/
theorem re_inner_le_of_coefMap {W : Finset (Fin n)} {K : OpSpace n q t α →L[ℂ] OpSpace n q t α}
    {K' : CopySpace W q d →L[ℂ] CopySpace W q d} (hs : IsSelfAdjoint K) (hK : Commute K (hsCLM (regionLow d t W α)))
    (h : ∀ p A a b, Intertwines (coefMap (t := t) (α := α) W d p A a b) K K') {β : ℝ}
    (hβ : ∀ y, (⟪y, K' y⟫_ℂ).re ≤ β * ‖y‖ ^ 2) {x : OpSpace n q t α} (hx : hsCLM (regionLow d t W α) x = x) :
    (⟪x, K x⟫_ℂ).re ≤ β * ‖x‖ ^ 2 := by
  refine Rqc.re_inner_le_of_intertwines (S := lowSpace q t α W d) hs (fun y hy => apply_mem_lowSpace hK hy) hβ
    (fun y hy hy0 => ?_) (mem_lowSpace.2 hx)
  obtain ⟨p, A, a, b, h1⟩ := exists_coefMap_ne_zero hy hy0
  exact ⟨_, h1, h p A a b⟩

/-- **A small rotation inside `S` moves an operator of degree at most `d` on `S` by at most `8 d θ` times its norm.** -/
theorem norm_smallRotation_sub_le {A S : Finset (Fin n)} (hAS : A ⊆ S) {θ : ℝ} (hθ : 0 ≤ θ) {h : UG (A → Fin q)}
    (hh : IsSmallRotation θ h) {x : OpSpace n q t α} (hx : hsCLM (regionLow d t S α) x = x) :
    ‖((refAction n q t α).R (regionRep A h) : OpSpace n q t α →L[ℂ] OpSpace n q t α) x - x‖ ≤ 8 * d * θ * ‖x‖ := by
  -- the rotation as a rotation of `S`
  obtain ⟨v, hv, hvh⟩ : ∃ v : UG (↥S → Fin q), IsSmallRotation θ v ∧ regionRep A h = embFstU (splitReg S q) v := by
    obtain ⟨U, hU, rfl⟩ : ∃ U, Disjoint A U ∧ S = A ∪ U :=
      ⟨S \ A, Finset.disjoint_sdiff, (Finset.union_sdiff_of_subset hAS).symm⟩
    refine ⟨embFstU (unionReg hU q) h, hh.embFstU _, ?_⟩
    rw [regionRep_eq_embFstU]
    exact Subtype.ext (embFst_splitReg_embFst_unionReg hU _).symm
  rw [hvh]
  obtain ⟨U, hU⟩ : ∃ U : OpSpace n q t α →L[ℂ] OpSpace n q t α, U = (refAction n q t α).R (embFstU (splitReg S q) v) :=
    ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : CopySpace S q d →L[ℂ] CopySpace S q d,
      U' = hsCLM (mulConjL (Rqc.tpowι d (v : Matrix (SiteReg S q) (SiteReg S q) ℂ))) := ⟨_, rfl⟩
  have hint : ∀ p B a b, Intertwines (coefMap (t := t) (α := α) S d p B a b) U U' := fun p B a b => by
    rw [hU, hU']
    exact intertwines_R p B a b v
  have hUU : U * star U = 1 := by
    rw [hU]
    exact Unitary.coe_mul_star_self _
  have hUU' : star U' * U' = 1 := by
    rw [hU']
    exact (Unitary.mem_iff.1 (hsCLM_mulConjL_mem_unitary (Rqc.tpowι_mem_unitaryGroup d v))).1
  have hcomm : Commute U (hsCLM (regionLow d t S α)) := by
    rw [hU]
    exact commute_R_regionLow S v
  have h1 := norm_apply_le_of_coefMap (K := U - 1) (K' := U' - 1) (β := 8 * d * θ)
    (hcomm.sub_left (Commute.one_left _)) (fun p B a b => (hint p B a b).sub Intertwines.one)
    (fun p B a b => by
      rw [star_sub, star_sub, star_one, star_one]
      exact ((hint p B a b).star_of_unitary hUU hUU').sub Intertwines.one)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
      obtain ⟨Y, rfl⟩ := vecE.surjective y
      have h2 := norm_conj_tpowι_sub_le_of_isSmallRotation (d := d) hθ hv Y
      rw [map_sub] at h2
      rw [hU', _root_.sub_apply, Rqc.hsCLM_vecE, mulConjL_apply]
      exact h2) hx
  rw [hU, _root_.sub_apply] at h1
  exact h1

end StrongKDesign

end
