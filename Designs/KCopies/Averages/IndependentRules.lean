import RqcLean.Entropy.Pinching.BlockCE
import Designs.KCopies.Averages.Support

/-!
# Rules for the independent twirl of a region

On the register `PReg n q p p' × α`, `F⁺_B = latFwdCE B` and `F⁻_B = latConjCE B` are the twirls of the sites `B` by a
Haar unitary on the forward and on the conjugate copies, `F_B = latIndepCE B = F⁻_B ∘ F⁺_B` is the independent twirl
(`Designs/KCopies/Averages/Independent.lean`), `E_B = regionCE B` uses
the same unitary on all copies, and `E_e = gateCE e` is the twirl of one gate.

## Main results

* `latFwdCE_empty`, `latConjCE_empty`, `latIndepCE_empty`: the twirl of no sites is the identity;
  `regionCE_latIndepCE`: `E_B ∘ F_B = F_B`.
* `gateCE_latIndepCE_comm` (and one version for each family of copies): `E_e` and `F_A` commute for an edge `e`
  disjoint from `A`.
* `latIndepCE_comm_of_disjoint`: twirls of disjoint regions commute; `latIndepCE_comp_of_subset`,
  `latIndepCE_latIndepCE_of_subset`: `F_L ∘ F_B = F_L` and `F_B ∘ F_L = F_L` for `B ⊆ L`; the same rules for `F⁺` and
  `F⁻`.
* `posSemidef_smul_latIndepCE_sub`, `posSemidef_smul_latIndepCE_sub'`: `X ⪯ q^{2(p+p')|L|} F_L X` for `X ⪰ 0`;
  `Drel_latIndepCE_le_index`: `D(ρ‖F_A ρ) ≤ 2 (p + p') |A| log q`.
* `Drel_latIndepCE_nonneg`; `Drel_latIndepCE_eq_add`: `D(ρ‖F_U ρ) = D(ρ‖E_U ρ) + D(E_U ρ‖F_U ρ)`;
  `Drel_latIndepCE_mono`, `Drel_latIndepCE_mono'`: `D(ρ‖F_S ρ) ≤ D(ρ‖F_T ρ)` for `S ⊆ T`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-! ## Composition of the twirls of nested and of disjoint regions -/

section Absorption

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Absorption**: for `B ⊆ R`, `F⁻_R (F⁻_B X) = F⁻_R X`. -/
theorem latConjCE_latConjCE_of_subset (hq : 1 ≤ q) {B R : Finset (Fin n)} (h : B ⊆ R)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α R (latConjCE p p' α B X) = latConjCE p p' α R X := by
  have hB := isCondExp_regionCE (q := q) 0 p' ((Fin p → StrongDesign.Reg n q) × α) B
  have hR := isCondExp_regionCE (q := q) 0 p' ((Fin p → StrongDesign.Reg n q) × α) R
  unfold latConjCE
  rw [pullMap_apply, pullMap_apply, pullMap_apply, submatrix_submatrix_symm,
    hB.comp_eq_of_comp_eq hR fun Y => regionCE_regionCE_of_subset 0 p' _ hq h Y]

/-- **Absorption**: for `B ⊆ R`, `F⁺_R (F⁺_B X) = F⁺_R X`. -/
theorem latFwdCE_latFwdCE_of_subset (hq : 1 ≤ q) {B R : Finset (Fin n)} (h : B ⊆ R)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α R (latFwdCE p p' α B X) = latFwdCE p p' α R X := by
  have hB := isCondExp_regionCE (q := q) p 0 ((Fin p' → StrongDesign.Reg n q) × α) B
  have hR := isCondExp_regionCE (q := q) p 0 ((Fin p' → StrongDesign.Reg n q) × α) R
  unfold latFwdCE
  rw [pullMap_apply, pullMap_apply, pullMap_apply, submatrix_submatrix_symm,
    hB.comp_eq_of_comp_eq hR fun Y => regionCE_regionCE_of_subset p 0 _ hq h Y]

end Absorption

section Composition

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem latIndepCE_apply (B : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α B X = latConjCE p p' α B (latFwdCE p p' α B X) := rfl

/-- Forward twirls of disjoint regions commute. -/
theorem latFwdCE_comm_of_disjoint {A B : Finset (Fin n)} (hd : Disjoint A B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α A (latFwdCE p p' α B X) = latFwdCE p p' α B (latFwdCE p p' α A X) := by
  rw [latFwdCE_eq_groupTwirl, latFwdCE_eq_groupTwirl]
  exact groupTwirl_comm_of_commute _ _
    (fun u v => ((actsOn_latFwdRep p p' α A u).commute_of_disjoint hd (actsOn_latFwdRep p p' α B v)).eq) X

/-- Conjugate twirls of disjoint regions commute. -/
theorem latConjCE_comm_of_disjoint {A B : Finset (Fin n)} (hd : Disjoint A B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α A (latConjCE p p' α B X) = latConjCE p p' α B (latConjCE p p' α A X) := by
  rw [latConjCE_eq_groupTwirl, latConjCE_eq_groupTwirl]
  exact groupTwirl_comm_of_commute _ _
    (fun u v => ((actsOn_latConjRep p p' α A u).commute_of_disjoint hd (actsOn_latConjRep p p' α B v)).eq) X

/-- **Independent twirls of disjoint regions commute.** -/
theorem latIndepCE_comm_of_disjoint {A B : Finset (Fin n)} (hd : Disjoint A B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α A (latIndepCE p p' α B X) = latIndepCE p p' α B (latIndepCE p p' α A X) := by
  simp only [latIndepCE_apply]
  rw [latFwdCE_latConjCE_comm p p' α A B, latFwdCE_comm_of_disjoint p p' α hd,
    latConjCE_comm_of_disjoint p p' α hd, latFwdCE_latConjCE_comm p p' α B A]

/-- For `B ⊆ L`, `F⁺_B (F⁺_L X) = F⁺_L X`. -/
theorem latFwdCE_latFwdCE_of_superset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latFwdCE p p' α B (latFwdCE p p' α L X) = latFwdCE p p' α L X := by
  simp only [latFwdCE, pullMap_apply, submatrix_submatrix_symm]
  rw [regionCE_regionCE_of_subset p 0 _ hq h]

/-- For `B ⊆ L`, `F⁻_B (F⁻_L X) = F⁻_L X`. -/
theorem latConjCE_latConjCE_of_superset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latConjCE p p' α B (latConjCE p p' α L X) = latConjCE p p' α L X := by
  simp only [latConjCE, pullMap_apply, submatrix_submatrix_symm]
  rw [regionCE_regionCE_of_subset 0 p' _ hq h]

/-- **Absorption**: for `B ⊆ L`, `F_L (F_B X) = F_L X`. -/
theorem latIndepCE_comp_of_subset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α L (latIndepCE p p' α B X) = latIndepCE p p' α L X := by
  simp only [latIndepCE_apply]
  rw [latFwdCE_latConjCE_comm p p' α L B, latFwdCE_latFwdCE_of_subset p p' α hq h,
    latConjCE_latConjCE_of_subset p p' α hq h]

/-- **`Fix F_L ⊆ Fix F_B`**: for `B ⊆ L`, `F_B (F_L X) = F_L X`. -/
theorem latIndepCE_latIndepCE_of_subset (hq : 1 ≤ q) {B L : Finset (Fin n)} (h : B ⊆ L)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    latIndepCE p p' α B (latIndepCE p p' α L X) = latIndepCE p p' α L X := by
  simp only [latIndepCE_apply]
  rw [latFwdCE_latConjCE_comm p p' α B L, latFwdCE_latFwdCE_of_superset p p' α hq h,
    latConjCE_latConjCE_of_superset p p' α hq h]

end Composition

/-! ## The empty region, and twirls of gates -/

section Gates

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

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

end Gates

/-! ## The index bound -/

section Index

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- **Index bound of the independent twirl on the lattice**: `X ⪯ q^{2(p+p')|L|} F_L X` for `X ⪰ 0`. -/
theorem posSemidef_smul_latIndepCE_sub (L : Finset (Fin n))
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    ((((q ^ L.card : ℕ) : ℝ) ^ (2 * (p + p'))) • latIndepCE p p' α L X - X).PosSemidef := by
  have hb : regionIndepCE (regionMixedEquiv (q := q) L p p' α) = latIndepCE p p' α L :=
    indepBridge_regionMixedEquiv L p p' α
  have h1 := (posSemidef_smul_indepCE_sub (d := q ^ L.card) (p := p) (p' := p')
    (hX.submatrix (regionMixedEquiv (q := q) L p p' α).symm)).submatrix (regionMixedEquiv (q := q) L p p' α)
  rw [← hb, regionIndepCE, pullMap_apply]
  convert h1 using 1
  ext z w
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Equiv.symm_apply_apply]

end Index

section IndexReal

variable {n q r r' : ℕ} (α : Type) [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

variable {α}

/-- The index bound of `F_A` with the constant `c = (q^{|A|})^{2((r+1)+(r'+1))}`. -/
theorem posSemidef_smul_latIndepCE_sub' (A : Finset (Fin n)) {Y : LatM} (hY : Y.PosSemidef) :
    ((((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1)))) • latIndepCE (r + 1) (r' + 1) α A Y - Y).PosSemidef := by
  have h := posSemidef_smul_latIndepCE_sub (q := q) (p := r + 1) (p' := r' + 1) (α := α) A hY
  have e : (((q ^ A.card : ℕ) : ℝ) ^ (2 * ((r + 1) + (r' + 1)))) = ((q : ℝ) ^ A.card) ^ (2 * ((r + 1) + (r' + 1))) := by
    push_cast
    ring
  rwa [e] at h

end IndexReal

section IndexEntropy

variable {n q : ℕ}

/-- **Index bound of the independent twirl**: `D(ρ‖F_A ρ) ≤ 2 (p + p') |A| log q`. -/
theorem Drel_latIndepCE_le_index (hq : 1 ≤ q) {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset (Fin n)) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α A ρ) ≤ 2 * ((p + p' : ℕ) : ℝ) * (A.card : ℝ) * Real.log q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h := posSemidef_smul_latIndepCE_sub (q := q) (p := p) (p' := p') (α := α) A hρ.posSemidef
  have hc : (0 : ℝ) < ((q ^ A.card : ℕ) : ℝ) ^ (2 * (p + p')) := by positivity
  refine (Rqc.Drel_le_log_of_posSemidef hρ.posSemidef htr
    ((isCondExp_latIndepCE (q := q) p p' α A).posDef hρ) hc h).trans (le_of_eq ?_)
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

end IndexEntropy

/-! ## The relative entropy to the independent twirl -/

section Nonneg

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

theorem Drel_latIndepCE_nonneg (S : Finset (Fin n)) {ρ : LatM} (hρ : ρ.PosDef) :
    0 ≤ Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ) :=
  (isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α S).Drel_nonneg_of_posDef hρ

end Nonneg

section Chain

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ

/-- `D(ρ‖F_U ρ) = D(ρ‖E_U ρ) + D(E_U ρ‖F_U ρ)`. -/
theorem Drel_latIndepCE_eq_add (U : Finset (Fin n)) (ρ : LatM) :
    Rqc.Drel ρ (latIndepCE p p' α U ρ) = Rqc.Drel ρ (regionCE p p' α U ρ) +
      Rqc.Drel (regionCE p p' α U ρ) (latIndepCE p p' α U ρ) := by
  have h := (isCondExp_regionCE (q := q) p p' α U).Drel_chain' ρ (latIndepCE p p' α U ρ)
  rwa [regionCE_latIndepCE] at h

end Chain

section Mono

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Monotonicity of the independent twirl**: `S ⊆ T → D(ρ‖F_S ρ) ≤ D(ρ‖F_T ρ)`. -/
theorem Drel_latIndepCE_mono (hq : 1 ≤ q) {S T : Finset (Fin n)} (h : S ⊆ T)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α S ρ) ≤ Rqc.Drel ρ (latIndepCE p p' α T ρ) := by
  have hS := isCondExp_latIndepCE (q := q) p p' α S
  have hT := isCondExp_latIndepCE (q := q) p p' α T
  have hc := hS.Drel_chain' ρ (latIndepCE p p' α T ρ)
  rw [latIndepCE_latIndepCE_of_subset p p' α hq h] at hc
  have hnn : 0 ≤ Rqc.Drel (latIndepCE p p' α S ρ) (latIndepCE p p' α T ρ) :=
    Rqc.Drel_nonneg (hS.posDef hρ).posSemidef (hT.posDef hρ) (by rw [hS.trace]; exact htr)
      (by rw [hT.trace]; exact htr)
  linarith

end Mono

section MonoImplicit

variable {n q : ℕ} {p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `D(σ‖F_S σ) ≤ D(σ‖F_T σ)` for `S ⊆ T`. -/
theorem Drel_latIndepCE_mono' (hq : 1 ≤ q) {S T : Finset (Fin n)} (hST : S ⊆ T)
    {σ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hσ : σ.PosDef) (htr : σ.trace.re = 1) :
    Rqc.Drel σ (latIndepCE p p' α S σ) ≤ Rqc.Drel σ (latIndepCE p p' α T σ) := by
  have hS := isCondExp_latIndepCE (n := n) (q := q) p p' α S
  have hT := isCondExp_latIndepCE (n := n) (q := q) p p' α T
  have h := hS.Drel_chain' σ (latIndepCE p p' α T σ)
  rw [latIndepCE_latIndepCE_of_subset p p' α hq hST] at h
  have h0 := Rqc.Drel_nonneg (hS.posDef hσ).posSemidef (hT.posDef hσ) (by rw [hS.trace]; exact htr)
    (by rw [hT.trace]; exact htr)
  linarith

end MonoImplicit

end StrongKDesign

end
