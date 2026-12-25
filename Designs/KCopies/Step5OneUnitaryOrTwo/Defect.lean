import Designs.KCopies.Step5OneUnitaryOrTwo.Commute
import RqcLean.Entropy.Weighted.Divergence
import Designs.KCopies.Averages.Region
import Designs.KCopies.Averages.Support
import RqcLean.Channel.TwirlCommute

/-!
# The Bell-weighted defect `h_A`

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`, weight `W_A = K_A + R u_A · 1` (`bellW`,
`Designs/KCopies/Pairs/PairWeightOperator.lean`), independent twirl `F_A = latIndepCE A`. For `R ≥ 0` and a
positive definite `ρ` the **Bell-weighted defect** is

  `h_A(ρ) = inf { V_A(ρ, τ) : τ ≻ 0, F_A τ = τ }`,   `V_A(ρ, τ) = re tr(W_A (ρ log ρ − ρ log τ − ρ + τ))`

(`bellV`, `bellAdm`, `bellH`). Every admissible `τ` commutes with `W_A` (`commute_bellW_of_latIndepCE`), so the
weighted-divergence lemmas of `RqcLean/Entropy/Weighted/Divergence.lean` apply.

## Main definitions

* `bellAdm α A`: the admissible references `τ ≻ 0` with `F_A τ = τ`;
* `bellV α R A ρ τ = re tr(W_A f(ρ, τ))`, `bellH α R A ρ = sInf (bellV α R A ρ '' bellAdm α A)`.

## Main results

All for `0 ≤ R` and `ρ ≻ 0`.

* (1) **`bellH_nonneg`** `0 ≤ h_A(ρ)`, **`bellH_le`** `h_A(ρ) ≤ V_A(ρ, τ)` for admissible `τ` (`1 ≤ q`);
* (2) **`bellH_convex`**: `h_A(a ρ₁ + b ρ₂) ≤ a h_A(ρ₁) + b h_A(ρ₂)` (`1 ≤ q`);
* (3) **`bellH_regionCE_le`**: `h_A(E_A ρ) ≤ h_A(ρ)` for the region twirl `E_A = regionCE A` (`1 ≤ q`);
* (4) **`bellH_empty`**: `h_∅(ρ) = 0` (`1 ≤ q`).

On the way: `bellH_groupTwirl_le` (a group twirl fixing `W_A` and preserving `Fix F_A` does not increase `h_A`),
`regionCE_bellK`, `regionCE_bellW` (`E_A W_A = W_A`). The bound for a gate that does not cross the boundary of `A`,
`bellH_gateCE_le`, is in `Designs/KCopies/Step6DefectShrinks/NonCrossing.lean`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

/-! ## The region twirl fixes `W_A` -/

section Region

theorem mixedCE_pairSum_kron_one {d p p' : ℕ} {β : Type*} [Fintype β] [DecidableEq β] :
    mixedCE d p p' β (pairSum d p p' ⊗ₖ (1 : Matrix β β ℂ)) = pairSum d p p' ⊗ₖ (1 : Matrix β β ℂ) := by
  refine groupTwirl_of_inRepCommutant haarU ?_
  rw [inRepCommutant_mixedRepA_iff]
  intro a b
  have : blk (pairSum d p p' ⊗ₖ (1 : Matrix β β ℂ)) a b = if a = b then pairSum d p p' else 0 := by
    ext i j
    simp only [blk, of_apply, kroneckerMap_apply, one_apply]
    split_ifs <;> simp
  rw [this]
  split_ifs
  · exact pairSum_inRepCommutant
  · intro g; simp

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

/-- `E_A K_A = K_A`. -/
theorem regionCE_bellK (hq : 1 ≤ q) (A : Finset (Fin n)) :
    regionCE (q := q) (r + 1) (r' + 1) α A (bellK α A) = bellK α A := by
  rw [bellK, map_smul, sum_latPair_eq_pairSum α hq A, map_smul, regionMixedBridge A (r + 1) (r' + 1) α,
    pullMap_apply, submatrix_submatrix_symm, mixedCE_pairSum_kron_one]

/-- `E_A W_A = W_A`. -/
theorem regionCE_bellW (hq : 1 ≤ q) (A : Finset (Fin n)) (R : ℝ) :
    regionCE (q := q) (r + 1) (r' + 1) α A (bellW α R A) = bellW α R A := by
  rw [bellW, map_add, map_smul, regionCE_bellK α hq A, (isCondExp_regionCE _ _ α A).map_one]

end Region

/-! ## The defect -/

section Defect

variable {r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The admissible references: `τ ≻ 0` with `F_A τ = τ`. -/
def bellAdm (A : Finset (Fin n)) : Set LatM :=
  {τ | τ.PosDef ∧ latIndepCE (r + 1) (r' + 1) α A τ = τ}

/-- `V_A(ρ, τ) = re tr(W_A (ρ log ρ − ρ log τ − ρ + τ))`. -/
def bellV (R : ℝ) (A : Finset (Fin n)) (ρ τ : LatM) : ℝ :=
  (bellW α R A * drelDens ρ τ).trace.re

/-- **The Bell-weighted defect** `h_A(ρ) = inf { V_A(ρ, τ) : τ ≻ 0, F_A τ = τ }`. -/
def bellH (R : ℝ) (A : Finset (Fin n)) (ρ : LatM) : ℝ :=
  sInf (bellV α R A ρ '' bellAdm α A)

variable {α}

theorem one_mem_bellAdm (A : Finset (Fin n)) : (1 : LatM) ∈ bellAdm α A :=
  ⟨PosDef.one, (isCondExp_latIndepCE (r + 1) (r' + 1) α A).map_one⟩

theorem bellV_image_nonempty (R : ℝ) (A : Finset (Fin n)) (ρ : LatM) :
    (bellV α R A ρ '' bellAdm α A).Nonempty :=
  ⟨_, Set.mem_image_of_mem _ (one_mem_bellAdm A)⟩

theorem commute_bellW_of_mem_bellAdm (hq : 1 ≤ q) (R : ℝ) {A : Finset (Fin n)} {τ : LatM}
    (hτ : τ ∈ bellAdm α A) : Commute (bellW α R A) τ :=
  commute_bellW_of_latIndepCE α hq R hτ.2

theorem bellV_nonneg (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin n)} {ρ τ : LatM} (hρ : ρ.PosDef)
    (hτ : τ ∈ bellAdm α A) : 0 ≤ bellV α R A ρ τ :=
  wdiv_nonneg (posSemidef_bellW hq hR A) hρ hτ.1 (commute_bellW_of_mem_bellAdm hq R hτ)

theorem bddBelow_bellV (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    BddBelow (bellV α R A ρ '' bellAdm α A) :=
  ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact bellV_nonneg hq hR hρ hτ⟩

/-- **(1) Nonnegativity**: `0 ≤ h_A(ρ)`. -/
theorem bellH_nonneg (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    0 ≤ bellH α R A ρ :=
  le_csInf (bellV_image_nonempty R A ρ) (by rintro _ ⟨τ, hτ, rfl⟩; exact bellV_nonneg hq hR hρ hτ)

/-- **(1) Upper bound by any admissible reference**: `h_A(ρ) ≤ V_A(ρ, τ)`. -/
theorem bellH_le (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {A : Finset (Fin n)} {ρ τ : LatM} (hρ : ρ.PosDef)
    (hτ : τ ∈ bellAdm α A) : bellH α R A ρ ≤ bellV α R A ρ τ :=
  csInf_le (bddBelow_bellV hq hR A hρ) (Set.mem_image_of_mem _ hτ)

/-- **(2) Convexity**: `h_A(a ρ₁ + b ρ₂) ≤ a h_A(ρ₁) + b h_A(ρ₂)`. -/
theorem bellH_convex (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ₁ ρ₂ : LatM}
    (hρ₁ : ρ₁.PosDef) (hρ₂ : ρ₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    bellH α R A (a • ρ₁ + b • ρ₂) ≤ a * bellH α R A ρ₁ + b * bellH α R A ρ₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨τ₁, hτ₁, rfl⟩, h₁⟩ :=
    exists_lt_of_csInf_lt (bellV_image_nonempty R A ρ₁) (lt_add_of_pos_right (bellH α R A ρ₁) hε)
  obtain ⟨_, ⟨τ₂, hτ₂, rfl⟩, h₂⟩ :=
    exists_lt_of_csInf_lt (bellV_image_nonempty R A ρ₂) (lt_add_of_pos_right (bellH α R A ρ₂) hε)
  have hτ : a • τ₁ + b • τ₂ ∈ bellAdm α A :=
    ⟨posDef_convex_comb hτ₁.1 hτ₂.1 ha hb hab, by
      rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hτ₁.2, hτ₂.2]⟩
  calc bellH α R A (a • ρ₁ + b • ρ₂) ≤ bellV α R A (a • ρ₁ + b • ρ₂) (a • τ₁ + b • τ₂) :=
        bellH_le hq hR (posDef_convex_comb hρ₁ hρ₂ ha hb hab) hτ
    _ ≤ a * bellV α R A ρ₁ τ₁ + b * bellV α R A ρ₂ τ₂ :=
        wdiv_convex_comb (posSemidef_bellW hq hR A) hρ₁ hρ₂ hτ₁.1 hτ₂.1
          (commute_bellW_of_mem_bellAdm hq R hτ₁) (commute_bellW_of_mem_bellAdm hq R hτ₂) ha hb hab
    _ ≤ a * (bellH α R A ρ₁ + ε) + b * (bellH α R A ρ₂ + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.le ha) (mul_le_mul_of_nonneg_left h₂.le hb)
    _ = a * bellH α R A ρ₁ + b * bellH α R A ρ₂ + ε := by linear_combination ε * hab

/-- **A group twirl that fixes `W_A` and maps `Fix F_A` to itself does not increase `h_A`.** -/
theorem bellH_groupTwirl_le {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (π : G →ₜ* unitaryGroup (PReg n q (r + 1) (r' + 1) × α) ℂ) (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {A : Finset (Fin n)} (hW : groupTwirl μ π (bellW α R A) = bellW α R A)
    (hadm : ∀ τ ∈ bellAdm α A, latIndepCE (r + 1) (r' + 1) α A (groupTwirl μ π τ) = groupTwirl μ π τ)
    {ρ : LatM} (hρ : ρ.PosDef) : bellH α R A (groupTwirl μ π ρ) ≤ bellH α R A ρ := by
  have hWπ : ∀ g, Commute (bellW α R A) (π g : LatM) := fun g => by
    have h := inRepCommutant_groupTwirl μ π (bellW α R A) g
    rw [hW] at h
    exact h.symm
  have hpos : ∀ X : LatM, X.PosDef → (groupTwirl μ π X).PosDef := fun X hX =>
    posDef_map_of_unital (groupTwirl μ π) (fun Y hY => posSemidef_groupTwirl μ π hY) (groupTwirl_one μ π) hX
  refine le_csInf (bellV_image_nonempty R A ρ) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hτ' : groupTwirl μ π τ ∈ bellAdm α A := ⟨hpos τ hτ.1, hadm τ hτ⟩
  exact (bellH_le hq hR (hpos ρ hρ) hτ').trans
    (wdiv_groupTwirl_le μ π (posSemidef_bellW hq hR A) hWπ hρ hτ.1 (commute_bellW_of_mem_bellAdm hq R hτ))

/-- An admissible reference is fixed by the region twirl `E_A`. -/
theorem regionCE_of_mem_bellAdm {A : Finset (Fin n)} {τ : LatM} (hτ : τ ∈ bellAdm α A) :
    regionCE (r + 1) (r' + 1) α A τ = τ := by
  have h := regionCE_latIndepCE (q := q) (r + 1) (r' + 1) α A τ
  rwa [hτ.2] at h

/-- **(4) The region twirl of `A` does not increase the defect**: `h_A(E_A ρ) ≤ h_A(ρ)`. -/
theorem bellH_regionCE_le (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellH α R A (regionCE (r + 1) (r' + 1) α A ρ) ≤ bellH α R A ρ := by
  have hadm : ∀ τ : LatM, τ ∈ bellAdm α A →
      latIndepCE (r + 1) (r' + 1) α A (regionCE (r + 1) (r' + 1) α A τ) = regionCE (r + 1) (r' + 1) α A τ := by
    intro τ hτ
    rw [regionCE_of_mem_bellAdm hτ, hτ.2]
  exact bellH_groupTwirl_le _ _ hq hR (regionCE_bellW α hq A R) hadm hρ

/-- **(5) The defect of the empty region vanishes**: `h_∅(ρ) = 0`. -/
theorem bellH_empty (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) {ρ : LatM} (hρ : ρ.PosDef) :
    bellH α R (∅ : Finset (Fin n)) ρ = 0 := by
  refine le_antisymm ?_ (bellH_nonneg hq hR ∅ hρ)
  have hadm : ρ ∈ bellAdm α (∅ : Finset (Fin n)) := ⟨hρ, latIndepCE_empty _ _ α ρ⟩
  refine (bellH_le hq hR hρ hadm).trans_eq ?_
  simp [bellV, drelDens]

end Defect

end StrongKDesign

end
