import RqcLean.Entropy.Pinching.Coherence
import Designs.KCopies.Pairs.IndependentPairs
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Designs.Strong.Additive.HigherMoments.Criteria.WitnessBlocks

/-!
# Pinching by the cells and gluing of the leaves

For the single-log strong `k`-design theorem on bounded-degree expanders (steps M1 and M2 of the plan). Fix an
order `v : Fin n ≃ Fin n` and a cell size `m ≥ 2` with `n % m ≤ n / m` (`Cells/Defs.lean`). `P` is the pinching
`famPinch (cellQ …)` by the projectors `Q_{cell i}` of the cells, `E = haarCE` the global twirl, `E_B = regionCE B`,
and `F⁺_B`, `F⁻_B`, `F_B = F⁻_B F⁺_B` the forward, conjugate and independent twirls of the sites `B`.

* **M1 (pinching).** `P E = E P = E`, so the chain rule gives `D(ρ‖Eρ) = D(ρ‖Pρ) + D(Pρ‖E Pρ)`, and
  `D(ρ‖Pρ) ≤ Σ_i D(ρ‖E_{cell i} ρ)`.
* **M2 (gluing).** `D(σ‖Eσ) ≤ D(σ‖F_univ σ) ≤ D(σ‖F⁺_univ σ) + D(σ‖F⁻_univ σ)`, and each family is glued along
  the virtual path of `v` (`Drel_haarCE_le_pfCpath_vEdgeSum` in the sectors `(p, 0)` and `(0, p')`); the virtual
  pair `j` lies in the leaf `leafSites v m j`, so `D(σ‖F^±_univ σ) ≤ C_path Σ_{j<n−1} D(σ‖F_{leafSites j} σ)`.

## Main results

* `famPinch_cellQ_haarCE`, `haarCE_famPinch_cellQ`: `P E = E` and `E P = E`.
* `Drel_haarCE_le_famPinch_cellQ_add` (M1):
  `D(ρ‖Eρ) ≤ Σ_i D(ρ‖E_{cell i} ρ) + D(Pρ‖F_univ Pρ)`.
* `Drel_latIndepCE_le_add`: `D(σ‖F_B σ) ≤ D(σ‖F⁺_B σ) + D(σ‖F⁻_B σ)`.
* `vEdgeDrel_le_regionCE_leafSites`: `D(ρ‖E_{vEdge v j} ρ) ≤ D(ρ‖E_{leafSites j} ρ)`.
* `Drel_latFwdCE_univ_le_leaves`, `Drel_latConjCE_univ_le_leaves` (M2 for each family):
  `D(σ‖F^±_univ σ) ≤ C_path Σ_{j<n−1} D(σ‖F_{leafSites j} σ)`.
* **`Drel_haarCE_le_cells_leaves`** (M1 + M2): in a sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`,
  `D(ρ‖Eρ) ≤ Σ_i D(ρ‖E_{cell i} ρ) + 2 C_path Σ_{j<n−1} D(Pρ‖F_{leafSites j} Pρ)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Pinching by the cells (M1) -/

section Pinching

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The pinching by the cells fixes the range of the global twirl: `P E = E`. -/
theorem famPinch_cellQ_haarCE (hq : 1 ≤ q) (v : Fin n ≃ Fin n) (m : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    famPinch (cellQ (q := q) p p' α v m) (haarCE p p' α X) = haarCE p p' α X := by
  refine (isProjFamily_cellQ (q := q) p p' α v m).famPinch_eq_self fun i => ?_
  rw [cellQ_apply, haarCE_eq_regionCE_univ]
  exact (latQ_mul_regionCE_of_subset p p' α hq (Finset.subset_univ (cellSites v m i)) X).symm

/-- The global twirl absorbs the pinching by the cells: `E P = E`. -/
theorem haarCE_famPinch_cellQ (hq : 1 ≤ q) (v : Fin n ≃ Fin n) (m : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (famPinch (cellQ (q := q) p p' α v m) X) = haarCE p p' α X :=
  (isProjFamily_cellQ (q := q) p p' α v m).isCondExp_famPinch.comp_eq_of_comp_eq
    (isCondExp_haarCE (n := n) (q := q) p p' α) (famPinch_cellQ_haarCE p p' α hq v m) X

/-- **M1 (pinching).** `D(ρ‖Eρ) ≤ Σ_i D(ρ‖E_{cell i} ρ) + D(Pρ‖F_univ Pρ)` for `ρ ≻ 0` of trace one. -/
theorem Drel_haarCE_le_famPinch_cellQ_add (hq : 1 ≤ q) (v : Fin n ≃ Fin n) (m : ℕ)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤
      ∑ i : Fin (n / m), Rqc.Drel ρ (regionCE p p' α (cellSites v m i) ρ) +
        Rqc.Drel (famPinch (cellQ (q := q) p p' α v m) ρ)
          (latIndepCE p p' α Finset.univ (famPinch (cellQ (q := q) p p' α v m) ρ)) := by
  have hQ := isProjFamily_cellQ (q := q) p p' α v m
  have hP := hQ.isCondExp_famPinch
  have hE := isCondExp_haarCE (n := n) (q := q) p p' α
  have hc := hP.Drel_chain' ρ (haarCE p p' α ρ)
  rw [famPinch_cellQ_haarCE p p' α hq v m] at hc
  have hσ : (famPinch (cellQ (q := q) p p' α v m) ρ).PosDef := hP.posDef hρ
  have hσtr : (famPinch (cellQ (q := q) p p' α v m) ρ).trace.re = 1 := by
    rw [hP.trace]
    exact htr
  have h2 := Drel_haarCE_le_latIndepCE_univ p p' α hσ hσtr
  rw [haarCE_famPinch_cellQ p p' α hq v m] at h2
  have h1 : Rqc.Drel ρ (famPinch (cellQ (q := q) p p' α v m) ρ) ≤
      ∑ i : Fin (n / m), Rqc.Drel ρ (regionCE p p' α (cellSites v m i) ρ) :=
    (IsProjFamily.Drel_famPinch_le_sum hρ hQ).trans (Finset.sum_le_sum fun i _ =>
      Drel_pinch_latQ_le_regionCE p p' α hq (Finset.Subset.refl (cellSites v m i)) hρ htr)
  linarith

end Pinching

/-! ## Gluing of the leaves (M2) -/

section Leaves

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `D(ρ‖F_B ρ) ≤ D(ρ‖F⁺_B ρ) + D(ρ‖F⁻_B ρ)` (chain rule for `F⁻_B`, data processing). -/
theorem Drel_latIndepCE_le_add (B : Finset (Fin n))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.Drel ρ (latIndepCE p p' α B ρ) ≤
      Rqc.Drel ρ (latFwdCE p p' α B ρ) + Rqc.Drel ρ (latConjCE p p' α B ρ) := by
  have hG := isCondExp_latConjCE (q := q) p p' α B
  have hF := isCondExp_latFwdCE (q := q) p p' α B
  have hc := hG.Drel_chain' ρ (latFwdCE p p' α B ρ)
  have hd := hG.Drel_le hρ (hF.posDef hρ)
  rw [latIndepCE_apply]
  linarith

/-- The virtual pair `j` lies in the leaf `leafSites v m j`:
`D(ρ‖E_{vEdge v j} ρ) ≤ D(ρ‖E_{leafSites j} ρ)` (chain rule for the gate twirl). -/
theorem vEdgeDrel_le_regionCE_leafSites (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    {j : ℕ} (hj : j + 1 < n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    vEdgeDrel p p' α v ρ j ≤ Rqc.Drel ρ (regionCE p p' α (leafSites v m j) ρ) := by
  rw [vEdgeDrel, dite_eq_left hj]
  have hG := isCondExp_gateCE (q := q) p p' α (vEdge v j hj)
  have hR := isCondExp_regionCE (q := q) p p' α (leafSites v m j)
  have hmem := vEdge_mem_leafSites v hm hr hj
  have hc := hG.Drel_chain' ρ (regionCE p p' α (leafSites v m j) ρ)
  rw [gateCE_regionCE p p' α (vEdge v j hj) hmem.1 hmem.2] at hc
  have h0 := Rqc.Drel_nonneg (hG.posDef hρ).posSemidef (hR.posDef hρ) (by rw [hG.trace]; exact htr)
    (by rw [hR.trace]; exact htr)
  linarith

/-- **M2, forward family.** `D(σ‖F⁺_univ σ) ≤ C_path Σ_{j<n−1} D(σ‖F_{leafSites j} σ)` for `p ≤ k`. -/
theorem Drel_latFwdCE_univ_le_leaves (hq : 2 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : p ≤ k) (hn : 2 ≤ n) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latFwdCE p p' α Finset.univ σ) ≤
      pfCpath q k Δ * ∑ j ∈ Finset.range (n - 1), Rqc.Drel σ (latIndepCE p p' α (leafSites v m j) σ) := by
  have hσ' : (σ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).PosDef :=
    hσ.submatrix (fwdSplit p p' α).symm.injective
  have htr' : (σ.submatrix (fwdSplit p p' α).symm (fwdSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']
    exact htr
  have hC : 0 ≤ pfCpath q k Δ :=
    mul_nonneg (le_trans (by norm_num) (pfKleaf_ge_four (by omega) hΔ)) (by unfold pfGamma; positivity)
  have h1 := Drel_haarCE_le_pfCpath_vEdgeSum p 0 ((Fin p' → StrongDesign.Reg n q) × α) hq hΔ hgap
    (Or.inr rfl) (by omega) hn v hσ' htr'
  rw [haarCE_eq_regionCE_univ, ← Drel_latFwdCE_eq p p' α Finset.univ hσ, vEdgeSum_eq_sum_range] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hC)
  have hj' : j + 1 < n := by
    rw [Finset.mem_range] at hj
    omega
  refine (vEdgeDrel_le_regionCE_leafSites p 0 ((Fin p' → StrongDesign.Reg n q) × α) v hm hr hj' hσ'
    htr').trans ?_
  rw [← Drel_latFwdCE_eq p p' α (leafSites v m j) hσ]
  exact Drel_latFwdCE_le_latIndepCE _ hσ htr

/-- **M2, conjugate family.** `D(σ‖F⁻_univ σ) ≤ C_path Σ_{j<n−1} D(σ‖F_{leafSites j} σ)` for `p' ≤ k`. -/
theorem Drel_latConjCE_univ_le_leaves (hq : 2 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hpk : p' ≤ k) (hn : 2 ≤ n) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latConjCE p p' α Finset.univ σ) ≤
      pfCpath q k Δ * ∑ j ∈ Finset.range (n - 1), Rqc.Drel σ (latIndepCE p p' α (leafSites v m j) σ) := by
  have hσ' : (σ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).PosDef :=
    hσ.submatrix (conjSplit p p' α).symm.injective
  have htr' : (σ.submatrix (conjSplit p p' α).symm (conjSplit p p' α).symm).trace.re = 1 := by
    rw [Rqc.trace_submatrix_equiv']
    exact htr
  have hC : 0 ≤ pfCpath q k Δ :=
    mul_nonneg (le_trans (by norm_num) (pfKleaf_ge_four (by omega) hΔ)) (by unfold pfGamma; positivity)
  have h1 := Drel_haarCE_le_pfCpath_vEdgeSum 0 p' ((Fin p → StrongDesign.Reg n q) × α) hq hΔ hgap
    (Or.inl rfl) (by omega) hn v hσ' htr'
  rw [haarCE_eq_regionCE_univ, ← Drel_latConjCE_eq p p' α Finset.univ hσ, vEdgeSum_eq_sum_range] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hC)
  have hj' : j + 1 < n := by
    rw [Finset.mem_range] at hj
    omega
  refine (vEdgeDrel_le_regionCE_leafSites 0 p' ((Fin p → StrongDesign.Reg n q) × α) v hm hr hj' hσ'
    htr').trans ?_
  rw [← Drel_latConjCE_eq p p' α (leafSites v m j) hσ]
  exact Drel_latConjCE_le_latIndepCE _ hσ htr

end Leaves

/-! ## Assembly (M1 + M2) -/

section Assembly

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- **M1 + M2.** In a sector `(r + 1, r' + 1)` with `r + r' + 2 ≤ k`, given `PathGapGe q k Δ`, `Δ > 0`, `q ≥ 2`,
for cells of size `m ≥ 2` with `n % m ≤ n / m` and every `ρ ≻ 0` of trace one, with `P` the pinching by the cells:
`D(ρ‖Eρ) ≤ Σ_i D(ρ‖E_{cell i} ρ) + 2 C_path Σ_{j<n−1} D(Pρ‖F_{leafSites j} Pρ)`. -/
theorem Drel_haarCE_le_cells_leaves (hq : 2 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hrk : r + r' + 2 ≤ k) (hn : 2 ≤ n) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    {ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE (r + 1) (r' + 1) α ρ) ≤
      ∑ i : Fin (n / m), Rqc.Drel ρ (regionCE (r + 1) (r' + 1) α (cellSites v m i) ρ) +
        2 * pfCpath q k Δ * ∑ j ∈ Finset.range (n - 1),
          Rqc.Drel (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)
            (latIndepCE (r + 1) (r' + 1) α (leafSites v m j)
              (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) := by
  have hP := (isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m).isCondExp_famPinch
  have hσ : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hP.posDef hρ
  have hσtr : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).trace.re = 1 := by
    rw [hP.trace]
    exact htr
  have h1 := Drel_haarCE_le_famPinch_cellQ_add (r + 1) (r' + 1) α (by omega) v m hρ htr
  have h2 := Drel_latIndepCE_le_add (r + 1) (r' + 1) α Finset.univ hσ
  have h3 := Drel_latFwdCE_univ_le_leaves (r + 1) (r' + 1) α hq hΔ hgap (by omega) hn v hm hr hσ hσtr
  have h4 := Drel_latConjCE_univ_le_leaves (r + 1) (r' + 1) α hq hΔ hgap (by omega) hn v hm hr hσ hσtr
  linarith

end Assembly

end StrongKDesign

end
