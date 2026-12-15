import StrongKDesign.Tools.BellDefect.Commute
import StrongKDesign.Tools.BellDefect.WeightedDiv
import StrongKDesign.Middle.LawCERegion
import StrongKDesign.Witness.Support
import RqcLean.Channel.TwirlCommute

/-!
# The Bell-weighted defect `h_A` and its monotonicity under gates that do not cross `∂A`

Sector `(r + 1, r' + 1)`, register `PReg n q (r + 1) (r' + 1) × α`, weight `W_A = K_A + R u_A · 1` (`bellW`,
`StrongKDesign/Tools/BellDefect/Crossing.lean`), independent twirl `F_A = latIndepCE A`. For `R ≥ 0` and a
positive definite `ρ` the **Bell-weighted defect** is

  `h_A(ρ) = inf { V_A(ρ, τ) : τ ≻ 0, F_A τ = τ }`,   `V_A(ρ, τ) = re tr(W_A (ρ log ρ − ρ log τ − ρ + τ))`

(`bellV`, `bellAdm`, `bellH`). Every admissible `τ` commutes with `W_A` (`commute_bellW_of_latIndepCE`), so the
weighted-divergence lemmas of `StrongKDesign/Tools/BellDefect/WeightedDiv.lean` apply.

## Main definitions

* `bellAdm α A`: the admissible references `τ ≻ 0` with `F_A τ = τ`;
* `bellV α R A ρ τ = re tr(W_A f(ρ, τ))`, `bellH α R A ρ = sInf (bellV α R A ρ '' bellAdm α A)`.

## Main results

All for `0 ≤ R` and `ρ ≻ 0`.

* (1) **`bellH_nonneg`** `0 ≤ h_A(ρ)`, **`bellH_le`** `h_A(ρ) ≤ V_A(ρ, τ)` for admissible `τ` (`1 ≤ q`);
* (2) **`bellH_convex`**: `h_A(a ρ₁ + b ρ₂) ≤ a h_A(ρ₁) + b h_A(ρ₂)` (`1 ≤ q`);
* (3) **`bellH_gateCE_le`**: `h_A(E_e ρ) ≤ h_A(ρ)` for a gate `e` with both endpoints in `A` or both outside
  `A` (`2 ≤ q`);
* (4) **`bellH_regionCE_le`**: `h_A(E_A ρ) ≤ h_A(ρ)` for the region twirl `E_A = regionCE A` (`1 ≤ q`);
* (5) **`bellH_empty`**: `h_∅(ρ) = 0` (`1 ≤ q`).

On the way: `bellH_groupTwirl_le` (a group twirl fixing `W_A` and preserving `Fix F_A` does not increase `h_A`),
`latIndepCE_empty` (`F_∅ = id`), `regionCE_latIndepCE` (`Fix F_B ⊆ Fix E_B`), `gateCE_latIndepCE_comm` (`E_e` and
`F_A` commute for `e` disjoint from `A`), `regionCE_bellK`, `regionCE_bellW` (`E_A W_A = W_A`),
`posSemidef_bellW`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q : ℕ}

/-! ## Structural facts about the twirls -/

section Twirls

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Every operator acts trivially on the empty region. -/
theorem fixesOn_empty (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    FixesOn p p' α (∅ : Finset (Fin n)) Y where
  supp _ _ _ := ⟨fun _ t ht => absurd ht (Finset.notMem_empty t), fun _ t ht => absurd ht (Finset.notMem_empty t)⟩
  dep w z' w₁ z₁' _ _ hw hz := by
    have e1 : w = w₁ := Prod.ext (Prod.ext (funext fun m => funext fun t => hw.1 m t (Finset.notMem_empty t))
      (funext fun l => funext fun t => hw.2.1 l t (Finset.notMem_empty t))) hw.2.2
    have e2 : z' = z₁' := Prod.ext (Prod.ext (funext fun m => funext fun t => hz.1 m t (Finset.notMem_empty t))
      (funext fun l => funext fun t => hz.2.1 l t (Finset.notMem_empty t))) hz.2.2
    rw [e1, e2]

theorem latFwdCE_empty (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α (∅ : Finset (Fin n)) X = X := by
  rw [latFwdCE_eq_groupTwirl]
  exact groupTwirl_of_inRepCommutant _ fun u =>
    ((actsOn_latFwdRep p p' α ∅ u).commute (fixesOn_empty p p' α X)).eq

theorem latConjCE_empty (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α (∅ : Finset (Fin n)) X = X := by
  rw [latConjCE_eq_groupTwirl]
  exact groupTwirl_of_inRepCommutant _ fun u =>
    ((actsOn_latConjRep p p' α ∅ u).commute (fixesOn_empty p p' α X)).eq

/-- **`F_∅ = id`.** -/
theorem latIndepCE_empty (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α (∅ : Finset (Fin n)) X = X := by
  rw [latIndepCE_apply, latFwdCE_empty, latConjCE_empty]

/-- **`Fix F_B ⊆ Fix E_B`**: the region twirl fixes the range of the independent twirl. -/
theorem regionCE_latIndepCE (B : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α B (latIndepCE p p' α B X) = latIndepCE p p' α B X := by
  have h2 : latIndepCE (q := q) p p' α B =
      pullMap (regionMixedEquiv (q := q) B p p' α) (indepCE (q ^ B.card) p p' (RegionSpec q B p p' α)) :=
    (indepBridge_regionMixedEquiv B p p' α).symm
  rw [regionMixedBridge B p p' α, h2]
  simp only [pullMap_apply, submatrix_submatrix_symm, mixedCE_indepCE]

/-- The gate unitaries of `e` act on the two sites of `e`. -/
theorem actsOn_gateRep (e : Edge n) (u : UG (Fin q × Fin q)) :
    ActsOn p p' α {e.1.1, e.1.2}
      (((parRepA p p' α).comp (gateRep e)) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
  have h₁ : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := Finset.mem_insert_self _ _
  have h₂ : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have e' : (((parRepA p p' α).comp (gateRep e)) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      ((parRepA p p' α).comp (regionRep {e.1.1, e.1.2}) (gateLocalU e h₁ h₂ u) :
        Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
    simp only [ContinuousMonoidHom.comp_toFun, regionRep_gateLocalU]
  rw [e']
  exact actsOn_parRepA_regionRep p p' α _ _

theorem gateCE_latFwdCE_comm (e : Edge n) {A : Finset (Fin n)} (hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (latFwdCE p p' α A X) = latFwdCE p p' α A (gateCE p p' α e X) := by
  rw [latFwdCE_eq_groupTwirl, gateCE]
  exact groupTwirl_comm_of_commute _ _
    (fun u v => ((actsOn_gateRep p p' α e u).commute_of_disjoint hd (actsOn_latFwdRep p p' α A v)).eq) X

theorem gateCE_latConjCE_comm (e : Edge n) {A : Finset (Fin n)} (hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (latConjCE p p' α A X) = latConjCE p p' α A (gateCE p p' α e X) := by
  rw [latConjCE_eq_groupTwirl, gateCE]
  exact groupTwirl_comm_of_commute _ _
    (fun u v => ((actsOn_gateRep p p' α e u).commute_of_disjoint hd (actsOn_latConjRep p p' α A v)).eq) X

/-- **`E_e` and `F_A` commute when `e` is disjoint from `A`.** -/
theorem gateCE_latIndepCE_comm (e : Edge n) {A : Finset (Fin n)}
    (hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (latIndepCE p p' α A X) = latIndepCE p p' α A (gateCE p p' α e X) := by
  rw [latIndepCE_apply, latIndepCE_apply, gateCE_latConjCE_comm p p' α e hd, gateCE_latFwdCE_comm p p' α e hd]

end Twirls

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

theorem bellU_nonneg (A : Finset (Fin n)) : 0 ≤ bellU q A := by
  unfold bellU
  positivity

/-- `W_A ⪰ 0` for `R ≥ 0`. -/
theorem posSemidef_bellW (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) (A : Finset (Fin n)) :
    (bellW (q := q) (r := r) (r' := r') α R A).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ := by
    rw [show ((((r + 1) * (r' + 1) : ℕ) : ℂ))⁻¹ = ((((((r + 1) * (r' + 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by positivity)
  have hK : (bellK (q := q) (r := r) (r' := r') α A).PosSemidef :=
    (posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => posSemidef_latPair α hq A i j).smul hc
  exact hK.add (PosSemidef.one.smul (Complex.zero_le_real.2 (mul_nonneg hR (bellU_nonneg A))))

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

/-- **(3) A gate that does not cross `∂A` does not increase the defect**: if both endpoints of `e` lie in `A`, or
both lie outside `A`, then `h_A(E_e ρ) ≤ h_A(ρ)`. -/
theorem bellH_gateCE_le (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) (e : Edge n) {A : Finset (Fin n)}
    (he : (e.1.1 ∈ A ∧ e.1.2 ∈ A) ∨ (e.1.1 ∉ A ∧ e.1.2 ∉ A)) {ρ : LatM} (hρ : ρ.PosDef) :
    bellH α R A (gateCE (r + 1) (r' + 1) α e ρ) ≤ bellH α R A ρ := by
  have hq1 : 1 ≤ q := by omega
  have hW : gateCE (q := q) (r + 1) (r' + 1) α e (bellW α R A) = bellW α R A := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gateCE_bellW_of_mem α hq e h1 h2 R
    · exact gateCE_bellW_of_not_mem α hq1 e h1 h2 R
  have hadm : ∀ τ : LatM, τ ∈ bellAdm α A →
      latIndepCE (r + 1) (r' + 1) α A (gateCE (r + 1) (r' + 1) α e τ) = gateCE (r + 1) (r' + 1) α e τ := by
    intro τ hτ
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfix : gateCE (r + 1) (r' + 1) α e τ = τ := by
        rw [← regionCE_of_mem_bellAdm hτ]
        exact gateCE_regionCE _ _ α e h1 h2 τ
      rw [hfix, hτ.2]
    · have hd : Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) A := by
        rw [Finset.disjoint_left]
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact h1
        · exact h2
      rw [← gateCE_latIndepCE_comm _ _ α e hd, hτ.2]
  exact bellH_groupTwirl_le _ _ hq1 hR hW hadm hρ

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
