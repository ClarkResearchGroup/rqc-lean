import Designs.Weak.Relative.HigherMoments.OneCopy.TwoRegions.LargeOverlap
import RqcLean.Haar.Weingarten.RegionGrowth
import RqcLean.Matrix.Projections.RandomStep

/-!
# Adding sites to a region, with a small random rotation

Part D of the plan, one step of Lemma 5. Let `Q`, `K`, `B` be disjoint sets of sites, where `K` and `B` are not empty
and contained in a set `S`. Suppose that an operator has low degree on `S`. Then it has almost no part with a small
Casimir operator on `Q ∪ K` and a large one on `Q ∪ K ∪ B`.

* `unionRot h`: the unitary on `K ∪ B` that belongs to a unitary `h` on pairs of configurations.
* `exists_integral_smallRotation_region_le`: `exists_integral_rotation_le` for sets of sites.
* **`exists_norm_regionVLow_step_le`**: the step.

**Proof idea.** A rotation of `K ∪ B` by an angle of order `θ` almost fixes the operator, because its degree on `S` is
small (`norm_smallRotation_sub_le`). But in the mean it raises the Casimir operator of `Q ∪ K` almost to the value on
`Q ∪ K ∪ B`, up to a power of `1 / θ`. The conclusion is `norm_specLow_mul_one_sub_specLow_le`.
-/

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc (hsCLM shiftRpow splitReg SiteReg)

variable {n q : ℕ} {Q K B : Finset (Fin n)}

/-- The unitary on the sites in `K ∪ B` that belongs to a unitary on pairs of configurations. -/
def unionRot (hKB : Disjoint K B) (h : Matrix.unitaryGroup (SiteReg K q × SiteReg B q) ℂ) :
    UG (↥(K ∪ B) → Fin q) := embFstU ((unionReg hKB q).trans (Equiv.prodPUnit.{0, 0} _).symm) h

theorem coe_unionRot (hKB : Disjoint K B) (h : Matrix.unitaryGroup (SiteReg K q × SiteReg B q) ℂ) :
    (unionRot hKB h : Matrix (↥(K ∪ B) → Fin q) (↥(K ∪ B) → Fin q) ℂ) =
      (h : Matrix (SiteReg K q × SiteReg B q) (SiteReg K q × SiteReg B q) ℂ).submatrix (unionReg hKB q)
        (unionReg hKB q) := by
  ext x y
  simp [unionRot, coe_embFstU, embFst_apply]

/-- The action of `unionRot h`, in the splitting of the register into `Q`, `K`, `B` and the other sites. -/
theorem regionRep_unionRot (hQ : Disjoint Q (K ∪ B)) (hKB : Disjoint K B)
    (h : Matrix.unitaryGroup (SiteReg K q × SiteReg B q) ℂ) :
    regionRep (K ∪ B) (unionRot hKB h) = embFstU (splitReg (Q ∪ (K ∪ B)) q)
      (embFstU (tripleReg hQ hKB q) (embSndU (Equiv.refl (SiteReg Q q × (SiteReg K q × SiteReg B q))) h)) := by
  rw [regionRep_eq_embFstU]
  refine Subtype.ext ?_
  change embFst (splitReg (K ∪ B) q) (unionRot hKB h : Matrix (↥(K ∪ B) → Fin q) (↥(K ∪ B) → Fin q) ℂ) =
    embFst (splitReg (Q ∪ (K ∪ B)) q) (embFst (tripleReg hQ hKB q) (embSnd (Equiv.refl _)
      (h : Matrix (SiteReg K q × SiteReg B q) (SiteReg K q × SiteReg B q) ℂ)))
  have h1 : embSnd (Equiv.refl (SiteReg Q q × (SiteReg K q × SiteReg B q)))
      (h : Matrix (SiteReg K q × SiteReg B q) (SiteReg K q × SiteReg B q) ℂ) =
      embFst (Equiv.prodComm _ _) (h : Matrix (SiteReg K q × SiteReg B q) (SiteReg K q × SiteReg B q) ℂ) :=
    (embFst_prodComm (Equiv.refl _) _).symm
  rw [coe_unionRot, embFst_splitReg_tripleReg_right hQ hKB, h1, embFst_embFst, embFst_embFst]
  ext x y
  simp only [embFst_apply, nestEquiv, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.prodAssoc_apply, Equiv.refl_apply,
    Prod.ext_iff, and_assoc]

/-- **Growth of a region under a small rotation.** For every `θ ∈ (0, 1]` there is a law of small rotations of `K ∪ B`
such that on every eigenvector of `regionV (Q ∪ (K ∪ B))` with eigenvalue `w ≥ (q^|K ∪ B| / θ)^C₀` the mean of
`(1 + regionV (Q ∪ K))^(-1/1024)` after the rotation is at most `(C θ⁻¹⁶ / w)^(1/1024)`. -/
theorem exists_integral_smallRotation_region_le : ∃ (C : ℝ) (m₀ : ℕ), 1 ≤ C ∧ 1 ≤ m₀ ∧ ∀ {n q : ℕ}
    {Q K B : Finset (Fin n)} (hQ : Disjoint Q (K ∪ B)) (hKB : Disjoint K B), 2 ≤ q → K.Nonempty → B.Nonempty →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        ∃ ν : Measure (Matrix.unitaryGroup (SiteReg K q × SiteReg B q) ℂ), IsProbabilityMeasure ν ∧
          (∀ᵐ h ∂ν, IsSmallRotation θ (unionRot hKB h)) ∧ ∀ (t : ℕ) (α : Type) [Fintype α] [DecidableEq α] (w : ℝ)
            (x : OpSpace n q t α), ((q : ℝ) ^ (K ∪ B).card / θ) ^ m₀ ≤ w →
              regionV q t α (Q ∪ (K ∪ B)) x = (w : ℂ) • x →
                ∫ h, (⟪((refAction n q t α).R (regionRep (K ∪ B) (unionRot hKB h)) :
                      OpSpace n q t α →L[ℂ] OpSpace n q t α) x,
                    shiftRpow 1 (regionV q t α (Q ∪ K)) (-(1 / 1024))
                      (((refAction n q t α).R (regionRep (K ∪ B) (unionRot hKB h)) :
                        OpSpace n q t α →L[ℂ] OpSpace n q t α) x)⟫_ℂ).re ∂ν ≤
                  (C * θ⁻¹ ^ 16 / w) ^ (1 / 1024 : ℝ) * ‖x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hmom⟩ := exists_smallRotation_moments
  obtain ⟨C₂, C₀, hC₂, hC₀, hint⟩ := exists_integral_rotation_le
  -- `C₁ ≤ 4^j` and `C₀ ≤ m`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, C₁ ≤ 4 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C₁ (by norm_num : (1 : ℝ) < 4)
    exact ⟨j, hj.le⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C₀ ≤ m := exists_nat_ge C₀
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ m := by linarith only [hC₀, hm]
    exact_mod_cast h1
  refine ⟨C₂ * C₁ ^ 8, (j + 2) * m, one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hC₁),
    Nat.mul_pos (by omega) hm1, ?_⟩
  intro n q Q K B hQ hKB hq hK hB θ hθ hθ1
  have hq0 : 1 ≤ q := by omega
  have := nonempty_region hq0 Q
  have hcard : ∀ {T : Finset (Fin n)}, T.Nonempty → 2 ≤ Fintype.card (SiteReg T q) := fun {T} hT => by
    rw [Rqc.card_SiteReg]
    exact hq.trans (Nat.le_self_pow (Finset.card_pos.2 hT).ne' q)
  obtain ⟨ν, hν, hsmall, hmom⟩ := hmom (hcard hK) (hcard hB) θ hθ hθ1
  refine ⟨ν, hν, hsmall.mono fun h hh => hh.embFstU _, fun t α _ _ w x hw hx => ?_⟩
  have hθi : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1
  obtain ⟨s, hs⟩ : ∃ s, s = θ⁻¹ := ⟨_, rfl⟩
  rw [← hs] at hθi hmom ⊢
  have hs1 : 1 ≤ C₁ * s ^ 2 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hθi)
  -- the condition on the eigenvalue
  obtain ⟨N, hN⟩ : ∃ N, N = (q : ℝ) ^ (K ∪ B).card := ⟨_, rfl⟩
  have hcardKB : (Fintype.card (SiteReg K q × SiteReg B q) : ℝ) = N := by
    rw [Fintype.card_prod, Rqc.card_SiteReg, Rqc.card_SiteReg, ← pow_add, ← Finset.card_union_of_disjoint hKB, hN,
      Nat.cast_pow]
  have hN4 : 4 ≤ N := by
    have h1 : 2 * 2 ≤ Fintype.card (SiteReg K q × SiteReg B q) := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul (hcard hK) (hcard hB)
    rw [← hcardKB]
    exact_mod_cast h1
  have hN0 : 0 < N := by linarith only [hN4]
  have hw' : ((Fintype.card (SiteReg K q × SiteReg B q) : ℝ) * (C₁ * s ^ 2)) ^ C₀ ≤ w := by
    rw [hcardKB]
    have h1 : N * (C₁ * s ^ 2) ≤ (N * s) ^ (j + 2) := by
      have h2 : C₁ ≤ N ^ j := hj.trans (pow_le_pow_left₀ (by norm_num) hN4 j)
      have h3 : N ^ j * 1 ≤ N ^ j * N := mul_le_mul_of_nonneg_left (by linarith only [hN4]) (by positivity)
      have h4 : (1 : ℝ) ≤ s ^ j := one_le_pow₀ hθi
      calc N * (C₁ * s ^ 2) ≤ N * (N ^ j * N * s ^ 2) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)) hN0.le
            linarith only [h2, h3]
        _ = N ^ (j + 2) * s ^ 2 * 1 := by ring
        _ ≤ N ^ (j + 2) * s ^ 2 * s ^ j := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (N * s) ^ (j + 2) := by ring
    have h2 : 1 ≤ N * (C₁ * s ^ 2) := one_le_mul_of_one_le_of_one_le (by linarith only [hN4]) hs1
    calc (N * (C₁ * s ^ 2)) ^ C₀ ≤ (N * (C₁ * s ^ 2)) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hm
      _ = (N * (C₁ * s ^ 2)) ^ m := Real.rpow_natCast _ _
      _ ≤ ((N * s) ^ (j + 2)) ^ m := pow_le_pow_left₀ (by linarith only [h2]) h1 m
      _ = (N / θ) ^ ((j + 2) * m) := by rw [← pow_mul, div_eq_mul_inv, ← hs]
      _ ≤ w := by
        rw [hN]
        exact hw
  -- the action of the three factors
  obtain ⟨P, hP⟩ : ∃ P, P = ((refAction n q t α).restrict (splitReg (Q ∪ (K ∪ B)) q)).restrict (tripleReg hQ hKB q) :=
    ⟨_, rfl⟩
  have hcas : (((Fintype.card (SiteReg Q q × (SiteReg K q × SiteReg B q)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas =
      regionV q t α (Q ∪ (K ∪ B)) := by
    rw [regionV_eq_tripleReg q t α hQ hKB, hP, ← LieAction.V_restrict]
    rfl
  have hV : P.V (Equiv.prodAssoc (SiteReg Q q) (SiteReg K q) (SiteReg B q)).symm = regionV q t α (Q ∪ K) := by
    rw [regionV_eq_tripleReg_left q t α hQ hKB (Finset.disjoint_of_subset_right Finset.subset_union_left hQ), hP,
      LieAction.V_restrict, LieAction.V_restrict]
  have hR : ∀ h, P.R (embSndU (Equiv.refl (SiteReg Q q × (SiteReg K q × SiteReg B q))) h) =
      (refAction n q t α).R (regionRep (K ∪ B) (unionRot hKB h)) := fun h => by
    rw [regionRep_unionRot hQ hKB, hP, LieAction.restrict_R, LieAction.restrict_R]
  have h1 := hint P (ν := ν) (m := C₁ * s ^ 2) (w := w) (x := x) (hcard hK) (hcard hB) hs1 hmom hw'
    (by rw [hcas]; exact hx)
  rw [hV] at h1
  simp only [hR] at h1
  have h2 : C₂ * (C₁ * s ^ 2) ^ 8 = C₂ * C₁ ^ 8 * s ^ 16 := by ring
  rw [h2] at h1
  refine (integral_congr_ae (.of_forall fun h => ?_)).trans_le h1
  simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **One step.** An operator of degree at most `d` on `S` has almost no part with `regionV (Q ∪ K) ≤ τ` and
`regionV (Q ∪ (K ∪ B)) > τ'`, if `K ∪ B ⊆ S` and `τ'` is much larger than `τ`. The angle `θ` is a free parameter. -/
theorem exists_norm_regionVLow_step_le : ∃ (C : ℝ) (m₀ : ℕ), 1 ≤ C ∧ 1 ≤ m₀ ∧ ∀ {n q t d : ℕ} {α : Type} [Fintype α]
    [DecidableEq α] {Q K B S : Finset (Fin n)}, Disjoint Q (K ∪ B) → Disjoint K B → 2 ≤ q → K.Nonempty → B.Nonempty →
      K ∪ B ⊆ S → ∀ {θ τ τ' : ℝ}, 0 < θ → θ ≤ 1 → 0 ≤ τ → ((q : ℝ) ^ (K ∪ B).card / θ) ^ m₀ ≤ τ' →
        ∀ {x : OpSpace n q t α}, hsCLM (regionLow d t S α) x = x →
          ‖regionVLow q t α (Q ∪ K) τ ((1 - regionVLow q t α (Q ∪ (K ∪ B)) τ') x)‖ ≤
            (8 * d * θ + √((1 + τ) ^ (1 / 1024 : ℝ) * (C * θ⁻¹ ^ 16 / τ') ^ (1 / 1024 : ℝ))) * ‖x‖ := by
  obtain ⟨C, m₀, hC, hm₀, hmain⟩ := exists_integral_smallRotation_region_le
  refine ⟨C, m₀, hC, hm₀, fun {n q t d α} _ _ {Q K B S} hQ hKB hq hK hB hS {θ τ τ'} hθ hθ1 hτ hτ' {x} hx => ?_⟩
  obtain ⟨ν, hν, hsmall, hint⟩ := hmain hQ hKB hq hK hB θ hθ hθ1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hτ'0 : 0 < τ' := lt_of_lt_of_le (pow_pos (div_pos (pow_pos hqpos _) hθ) _) hτ'
  have hCθ : 0 ≤ C * θ⁻¹ ^ 16 := mul_nonneg (by linarith only [hC]) (pow_nonneg (inv_nonneg.2 hθ.le) _)
  have hsub : Q ∪ K ⊆ Q ∪ (K ∪ B) := Finset.union_subset_union_right Finset.subset_union_left
  refine Rqc.norm_specLow_mul_one_sub_specLow_le (ν := ν) (r := 1 / 1024)
    (U := fun h => ((refAction n q t α).R (regionRep (K ∪ B) (unionRot hKB h)) :
      OpSpace n q t α →L[ℂ] OpSpace n q t α)) ?_ (fun h => Unitary.coe_star_mul_self _) (fun h => ?_)
    (regionV_nonneg _) (regionV_nonneg _)
    (commute_regionV (Or.inl hsub)) (by norm_num) (Real.rpow_nonneg (div_nonneg hCθ hτ'0.le) _) hτ
    (fun c y hy hc => ?_) ?_
  · -- continuity of the action
    exact (refAction n q t α).continuous_R.comp ((regionRep (K ∪ B)).continuous_toFun.comp 
      (continuous_embFstU ((unionReg hKB q).trans (Equiv.prodPUnit _).symm)))
  · -- the rotation is inside the larger region
    rw [regionRep_eq_embFstU]
    exact commute_R_regionV (Or.inl Finset.subset_union_right) _
  · -- the mean on an eigenvector
    refine (hint t α c y (hτ'.trans hc.le) hy).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine Real.rpow_le_rpow (div_nonneg hCθ (hτ'0.trans hc).le) ?_ (by norm_num)
    exact div_le_div_of_nonneg_left hCθ hτ'0 hc.le
  · exact hsmall.mono fun h hh => norm_smallRotation_sub_le hS hθ.le hh hx

end StrongKDesign

end
