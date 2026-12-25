import StrongKDesign.Middle.IndepGlue
import StrongKDesign.Middle.RegionBridge

/-!
# The independent twirl of the region bridge

Wave 5; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`) (5.17). The independent twirl pulled
back along a region bridge `e` equals the lattice twirl `latIndepCE B` if `IndepBridge` holds
(`regionIndepCE e = latIndepCE B`, `StrongKDesign/Middle/IndepGlue.lean`). This file proves `IndepBridge` for the
region relabelling `regionEquiv B φ` of `StrongKDesign/Middle/RegionBridge.lean`. As for the mixed twirl
(`regionMixedBridge_regionEquiv`), the forward and the conjugate representations of the two sides have the same range
of matrices, so the twirls agree (`Rqc.groupTwirl_eq_of_range`); the independent twirl is their composition.

## Main results

* `fwd_embedRegion_kron_one`, `conj_embedRegion_kron_one`: the matrix identities behind the bridges;
* `pullMap_regionEquiv_fwdCE`, `pullMap_regionEquiv_conjCE`: `pullMap e fwdCE = latFwdCE B`,
  `pullMap e conjCE = latConjCE B` for `e = regionEquiv B φ`;
* `Drel_latFwdCE_eq`, `Drel_latConjCE_eq`: `D(ρ‖F^±_B ρ)` is the relative entropy to the ordinary-sector region twirl
  in the relabelled basis (`fwdSplit`, `conjSplit`);
* `pullMap_mixedCE_regionIndepCE`: the pulled-back mixed twirl fixes the output of the pulled-back independent twirl;
* **`indepBridge_regionEquiv`**, **`indepBridge_regionMixedEquiv`**: `IndepBridge` for the region relabelling.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The matrix identities -/

section Identities

variable (B : Finset (Fin n)) {h : ℕ} (p p' : ℕ) (α : Type*)

theorem eq_iff_regionParts_fun {m : ℕ} (φ : (↥B → Fin q) ≃ Fin h) (x y : Fin m → StrongDesign.Reg n q) :
    x = y ↔ ((fun j => φ (restrictB B (x j))) = fun j => φ (restrictB B (y j))) ∧
      (fun j => restrictB Bᶜ (x j)) = fun j => restrictB Bᶜ (y j) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext j
    have e1 : restrictB B (x j) = restrictB B (y j) := φ.injective (congrFun h1 j)
    have e2 : restrictB Bᶜ (x j) = restrictB Bᶜ (y j) := congrFun h2 j
    calc x j = (regionSplit B).symm (restrictB B (x j), restrictB Bᶜ (x j)) := (regionSplit_symm_restrictB B _).symm
      _ = (regionSplit B).symm (restrictB B (y j), restrictB Bᶜ (y j)) := by rw [e1, e2]
      _ = y j := regionSplit_symm_restrictB B _

theorem agreeOff_all_iff {m : ℕ} (x y : Fin m → StrongDesign.Reg n q) :
    (∀ i, AgreeOff B (x i) (y i)) ↔ (fun i => restrictB Bᶜ (x i)) = fun i => restrictB Bᶜ (y i) :=
  ⟨fun hA => funext fun i => agreeOff_iff_compl.1 (hA i), fun hA i => agreeOff_iff_compl.2 (congrFun hA i)⟩

variable [DecidableEq α]

/-- In the region relabelling, the forward region operator `(∏_i u_B ⊗ 1) ⊗ 1_α` is `(ũ^{⊗p} ⊗ 1) ⊗ 1`,
`ũ = reindex φ φ u`. -/
theorem fwd_embedRegion_kron_one (φ : (↥B → Fin q) ≃ Fin h) (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    (copyProd p (embedRegion B u) ⊗ₖ
        (1 : Matrix (Fin p' → StrongDesign.Reg n q) (Fin p' → StrongDesign.Reg n q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) =
      ((tpow p (Matrix.reindex φ φ u) ⊗ₖ (1 : Matrix (Idx h p') (Idx h p') ℂ)) ⊗ₖ
        (1 : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ)).submatrix
        (regionEquiv B φ) (regionEquiv B φ) := by
  ext ⟨⟨x₁, x₂⟩, a⟩ ⟨⟨y₁, y₂⟩, b⟩
  rw [Matrix.submatrix_apply, regionEquiv_apply, regionEquiv_apply]
  simp only [kroneckerMap_apply, copyProd, Matrix.of_apply, embedRegion, tpow_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply, Prod.mk.injEq]
  have hx₂ := eq_iff_regionParts_fun B φ x₂ y₂
  have hx₁ := agreeOff_all_iff B x₁ y₁
  by_cases hA : ∀ i, AgreeOff B (x₁ i) (y₁ i)
  · have hO := hx₁.1 hA
    rw [Finset.prod_congr rfl fun i _ => ite_eq_left (hA i)]
    split_ifs <;> first | rfl | (simp only [mul_one, mul_zero]; done) | (exfalso; tauto)
  · have hO : ¬((fun i => restrictB Bᶜ (x₁ i)) = fun i => restrictB Bᶜ (y₁ i)) := fun h' => hA (hx₁.2 h')
    obtain ⟨i, hi⟩ := not_forall.1 hA
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    split_ifs <;> first | rfl | (simp only [mul_one, mul_zero]; done) | (exfalso; tauto)

/-- In the region relabelling, the conjugate region operator `(1 ⊗ ∏_j conj v_B) ⊗ 1_α` is
`(1 ⊗ conj ṽ^{⊗p'}) ⊗ 1`, `ṽ = reindex φ φ v`. -/
theorem conj_embedRegion_kron_one (φ : (↥B → Fin q) ≃ Fin h) (v : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    ((1 : Matrix (Fin p → StrongDesign.Reg n q) (Fin p → StrongDesign.Reg n q) ℂ) ⊗ₖ
        copyProdConj p' (embedRegion B v)) ⊗ₖ (1 : Matrix α α ℂ) =
      (((1 : Matrix (Idx h p) (Idx h p) ℂ) ⊗ₖ (tpow p' (Matrix.reindex φ φ v)).map (starRingEnd ℂ)) ⊗ₖ
        (1 : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ)).submatrix
        (regionEquiv B φ) (regionEquiv B φ) := by
  ext ⟨⟨x₁, x₂⟩, a⟩ ⟨⟨y₁, y₂⟩, b⟩
  rw [Matrix.submatrix_apply, regionEquiv_apply, regionEquiv_apply]
  simp only [kroneckerMap_apply, copyProdConj, Matrix.of_apply, embedRegion, tpow_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, map_prod, Matrix.one_apply,
    Prod.mk.injEq]
  have hx₁ := eq_iff_regionParts_fun B φ x₁ y₁
  have hx₂ := agreeOff_all_iff B x₂ y₂
  by_cases hA : ∀ j, AgreeOff B (x₂ j) (y₂ j)
  · have hO := hx₂.1 hA
    rw [Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (hA j)]]
    split_ifs <;> first | rfl | (simp only [mul_one, mul_zero, zero_mul]; done) | (exfalso; tauto)
  · have hO : ¬((fun i => restrictB Bᶜ (x₂ i)) = fun i => restrictB Bᶜ (y₂ i)) := fun h' => hA (hx₂.2 h')
    obtain ⟨j, hj⟩ := not_forall.1 hA
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right hj, star_zero])]
    split_ifs <;> first | rfl | (simp only [mul_one, mul_zero, zero_mul]; done) | (exfalso; tauto)

end Identities

/-! ## The bridges -/

section Bridge

variable (B : Finset (Fin n)) {h : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem reindex_reindex_symm (φ : (↥B → Fin q) ≃ Fin h) (V : Matrix (Fin h) (Fin h) ℂ) :
    Matrix.reindex φ φ (Matrix.reindex φ.symm φ.symm V) = V := by
  ext i j
  simp

/-- **The forward bridge**: `pullMap (regionEquiv B φ) fwdCE = latFwdCE B`. -/
theorem pullMap_regionEquiv_fwdCE (φ : (↥B → Fin q) ≃ Fin h) :
    pullMap (regionEquiv B φ) (fwdCE h p p' (RegionSpec q B p p' α)) = latFwdCE p p' α B := by
  rw [fwdCE, pullMap_groupTwirl, latFwdCE_eq_groupTwirl]
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ ?_ ?_ X
  · intro V
    refine ⟨⟨Matrix.reindex φ.symm φ.symm (V : Matrix (Fin h) (Fin h) ℂ), Rqc.reindex_mem_unitary φ.symm V.2⟩, ?_⟩
    rw [coe_pullRep, coe_fwdRepA, coe_latFwdRep, fwd_embedRegion_kron_one B p p' α φ, reindex_reindex_symm]
  · intro u
    refine ⟨⟨Matrix.reindex φ φ (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ), Rqc.reindex_mem_unitary φ u.2⟩, ?_⟩
    exact (coe_latFwdRep p p' α B u).trans (fwd_embedRegion_kron_one B p p' α φ _)

/-- **The conjugate bridge**: `pullMap (regionEquiv B φ) conjCE = latConjCE B`. -/
theorem pullMap_regionEquiv_conjCE (φ : (↥B → Fin q) ≃ Fin h) :
    pullMap (regionEquiv B φ) (conjCE h p p' (RegionSpec q B p p' α)) = latConjCE p p' α B := by
  rw [conjCE, pullMap_groupTwirl, latConjCE_eq_groupTwirl]
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ ?_ ?_ X
  · intro V
    refine ⟨⟨Matrix.reindex φ.symm φ.symm (V : Matrix (Fin h) (Fin h) ℂ), Rqc.reindex_mem_unitary φ.symm V.2⟩, ?_⟩
    rw [coe_pullRep, coe_conjRepA, coe_latConjRep, conj_embedRegion_kron_one B p p' α φ, reindex_reindex_symm]
  · intro u
    refine ⟨⟨Matrix.reindex φ φ (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ), Rqc.reindex_mem_unitary φ u.2⟩, ?_⟩
    exact (coe_latConjRep p p' α B u).trans (conj_embedRegion_kron_one B p p' α φ _)

/-- **`IndepBridge` for the region relabelling**: `regionIndepCE (regionEquiv B φ) = latIndepCE B`. -/
theorem indepBridge_regionEquiv (φ : (↥B → Fin q) ≃ Fin h) :
    IndepBridge p p' α B (regionEquiv (p := p) (p' := p') (α := α) B φ) := by
  rw [IndepBridge, regionIndepCE, indepCE, pullMap_comp, pullMap_regionEquiv_fwdCE, pullMap_regionEquiv_conjCE]
  rfl

/-- **`IndepBridge` for the bridge with block dimension `q^{|B|}`.** -/
theorem indepBridge_regionMixedEquiv : IndepBridge p p' α B (regionMixedEquiv (q := q) B p p' α) :=
  indepBridge_regionEquiv B p p' α (regionFinEquiv B)

end Bridge

/-! ## Consequences for the region twirls -/

section MixedIndep

/-- `F_B = E_B F_B` on the lattice register: the pulled-back mixed twirl fixes the pulled-back independent twirl. -/
theorem pullMap_mixedCE_regionIndepCE {n q p p' h : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : PReg n q p p' × α ≃ MReg h p p' β)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    pullMap e (mixedCE h p p' β) (regionIndepCE e X) = regionIndepCE e X := by
  rw [regionIndepCE, pullMap_apply, pullMap_apply, submatrix_submatrix_symm, mixedCE_indepCE]

end MixedIndep

/-! ## The forward and conjugate twirls as ordinary-sector region twirls -/

section OrdinarySector

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `D(ρ‖F⁺_B ρ)` is the relative entropy to the region twirl of the sector `(p, 0)` in the basis relabelled by
`fwdSplit` (conjugate copies in the reference). -/
theorem Drel_latFwdCE_eq (B : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) :
    Rqc.Drel ρ (latFwdCE p p' α B ρ) =
      Rqc.Drel (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)
        (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
          (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)) := by
  have hρ' : (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hρ.submatrix (fwdSplit p p' α).symm.injective
  have hback : (latFwdCE p p' α B ρ).submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm =
      regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm) := by
    rw [latFwdCE, pullMap_apply, submatrix_submatrix_symm]
  have hfwd : latFwdCE p p' α B ρ =
      (regionCE p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm)).submatrix (fwdSplit p p' α)
          (fwdSplit p p' α) := rfl
  refine le_antisymm ?_ ?_
  · have h := Drel_submatrix_le (fwdSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ B).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hfwd] at h
  · rw [← hback]
    exact Drel_submatrix_le (fwdSplit p p' α).symm hρ ((isCondExp_latFwdCE p p' α B).posDef hρ)

/-- `D(ρ‖F⁻_B ρ)` is the relative entropy to the region twirl of the sector `(0, p')` in the basis relabelled by
`conjSplit` (forward copies in the reference). -/
theorem Drel_latConjCE_eq (B : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) :
    Rqc.Drel ρ (latConjCE p p' α B ρ) =
      Rqc.Drel (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)
        (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
          (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)) := by
  have hρ' : (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hρ.submatrix (conjSplit p p' α).symm.injective
  have hback : (latConjCE p p' α B ρ).submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm =
      regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm) := by
    rw [latConjCE, pullMap_apply, submatrix_submatrix_symm]
  have hconj : latConjCE p p' α B ρ =
      (regionCE 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
        (ρ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm)).submatrix (conjSplit p p' α)
          (conjSplit p p' α) := rfl
  refine le_antisymm ?_ ?_
  · have h := Drel_submatrix_le (conjSplit p p' α) hρ' ((isCondExp_regionCE _ _ _ B).posDef hρ')
    rwa [submatrix_symm_submatrix, ← hconj] at h
  · rw [← hback]
    exact Drel_submatrix_le (conjSplit p p' α).symm hρ ((isCondExp_latConjCE p p' α B).posDef hρ)

end OrdinarySector

end StrongKDesign

end
