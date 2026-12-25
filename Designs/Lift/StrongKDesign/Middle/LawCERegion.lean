import StrongKDesign.Middle.LawCE

/-!
# Region twirls and site-major order on the parallel register

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P1 (region embedding); Eisert notes
(`Notes/strong_designs_lattice_rewrite.pdf`) §4: the twirl `E_B` over a Haar unitary on a set `B` of sites. Notation
of `StrongKDesign/Middle/LawCE.lean`.

## Main definitions

* `AgreeOff B x y`: the configurations `x, y` of the register agree off the region `B : Finset (Fin n)`;
  `restrictB B x : ↥B → Fin q`; `extendB B x a`: `a` on `B`, `x` off `B`.
* `embedRegion B u`: a unitary `u` on the sites of `B` (index `↥B → Fin q`) acting on the register;
  `regionRep B : UG (↥B → Fin q) →ₜ* UG (Reg n q)`.
* `regionCE p p' α B`: the twirl `X ↦ ∫ (R(u_B) ⊗ 1) X (R(u_B) ⊗ 1)† du` over a Haar unitary on `B`, a CE
  (`isCondExp_regionCE`).
* `gateLocal B e h₁ h₂ u`: for an edge `e` inside `B`, the gate `u` on `e` as a unitary on the sites of `B`
  (`embedRegion_gateLocal : embedRegion B (gateLocal …) = embedGate e u`, `gateLocal_mem`).
* `subLocal`, `subLocalU`: a unitary on the sites of `R ⊆ R'` as a unitary on the sites of `R'`
  (`exists_regionRep_eq_of_subset` includes the case `q = 0`).
* `edgeConf q e`: a pair of values as a configuration of the two endpoints of `e`; `gateLocal_edgeConf`: every operator
  on the two endpoints is a gate on `e`.

## Main results

* `embedRegion_mul`, `embedRegion_one`, `conjTranspose_embedRegion`, `embedRegion_mem_unitary`,
  `embedRegion_apply_extendB`.
* `haarCE_regionCE`: the global twirl absorbs every region twirl, `E ∘ E_B = E`.
* `haarCE_eq_regionCE_univ`: the global twirl is the region twirl of all sites.
* `regionCE_regionCE_of_subset`: `E_R ∘ E_{R'} = E_{R'}` for `R ⊆ R'`.
* `gateCE_regionCE`, `regionCE_gateCE`: for an edge `e ⊆ B`, `E_e ∘ E_B = E_B` and `E_B ∘ E_e = E_B`.

## Site-major order

* `siteMajor p p' : PReg n q p p' ≃ (Fin n → Loc q p p')`, `Loc q p p' = (Fin p → Fin q) × (Fin p' → Fin q)`: the
  parallel register as a register of `n` sites with local dimension `q^{p+p'}`.
* `embedGateL e v`: a two-site operator on a register with any local alphabet; `locRep p p' u = u^{⊗p} ⊗ ū^{⊗p'}`
  on two sites.
* `parRep_embedGate_siteMajor`: in site-major order `R(embedGate e u) = embedGateL e (locRep p p' u)`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Configurations on a region -/

section Config

variable (B : Finset (Fin n))

/-- `x` and `y` agree off the region `B`. -/
def AgreeOff (x y : Reg n q) : Prop := ∀ k, k ∉ B → x k = y k

instance (x y : Reg n q) : Decidable (AgreeOff B x y) := by
  unfold AgreeOff; infer_instance

variable {B}

theorem AgreeOff.refl (x : Reg n q) : AgreeOff B x x := fun _ _ => rfl

theorem AgreeOff.symm {x y : Reg n q} (h : AgreeOff B x y) : AgreeOff B y x := fun k hk => (h k hk).symm

theorem AgreeOff.trans {x y z : Reg n q} (h : AgreeOff B x y) (h' : AgreeOff B y z) : AgreeOff B x z :=
  fun k hk => (h k hk).trans (h' k hk)

variable (B)

/-- The restriction of a configuration to the region `B`. -/
def restrictB (x : Reg n q) : ↥B → Fin q := fun k => x k

/-- The configuration equal to `a` on `B` and to `x` off `B`. -/
def extendB (x : Reg n q) (a : ↥B → Fin q) : Reg n q := fun k => if h : k ∈ B then a ⟨k, h⟩ else x k

theorem restrictB_extendB (x : Reg n q) (a : ↥B → Fin q) : restrictB B (extendB B x a) = a :=
  funext fun k => by simp [restrictB, extendB, k.2]

theorem agreeOff_extendB (x : Reg n q) (a : ↥B → Fin q) : AgreeOff B x (extendB B x a) :=
  fun k hk => by simp [extendB, hk]

theorem extendB_restrictB {x z : Reg n q} (h : AgreeOff B x z) : extendB B x (restrictB B z) = z := by
  funext k
  by_cases hk : k ∈ B
  · simp [extendB, restrictB, hk]
  · simp [extendB, hk, h k hk]

theorem eq_iff_agreeOff_restrictB {x y : Reg n q} : x = y ↔ AgreeOff B x y ∧ restrictB B x = restrictB B y := by
  refine ⟨fun h => h ▸ ⟨AgreeOff.refl x, rfl⟩, fun ⟨h1, h2⟩ => funext fun k => ?_⟩
  by_cases hk : k ∈ B
  · exact congrFun h2 ⟨k, hk⟩
  · exact h1 k hk

/-- Summing over the configurations that agree with `x` off `B` is summing over configurations of `B`. -/
theorem sum_agreeOff (x : Reg n q) (g : (↥B → Fin q) → ℂ) :
    ∑ z, (if AgreeOff B x z then g (restrictB B z) else 0) = ∑ a, g a := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (restrictB B) (extendB B x) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, agreeOff_extendB B x a⟩
  · intro z hz
    exact extendB_restrictB B (Finset.mem_filter.1 hz).2
  · intro a _
    exact restrictB_extendB B x a
  · intro z _
    rfl

end Config

/-! ## Unitaries on a region -/

section Embed

variable (B : Finset (Fin n))

/-- The unitary `u` on the sites of `B` acting on the register. -/
def embedRegion (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) : Matrix (Reg n q) (Reg n q) ℂ :=
  Matrix.of fun x y => if AgreeOff B x y then u (restrictB B x) (restrictB B y) else 0

theorem embedRegion_apply_extendB (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) (x : Reg n q)
    (a b : ↥B → Fin q) : embedRegion B u (extendB B x a) (extendB B x b) = u a b := by
  simp only [embedRegion, Matrix.of_apply, restrictB_extendB]
  rw [ite_eq_left ((agreeOff_extendB B x a).symm.trans (agreeOff_extendB B x b))]

theorem embedRegion_mul (u v : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    embedRegion B u * embedRegion B v = embedRegion B (u * v) := by
  ext x y
  simp only [Matrix.mul_apply, embedRegion, Matrix.of_apply]
  by_cases hxy : AgreeOff B x y
  · rw [ite_eq_left hxy]
    have e : ∀ z, (if AgreeOff B x z then u (restrictB B x) (restrictB B z) else 0) *
        (if AgreeOff B z y then v (restrictB B z) (restrictB B y) else 0) =
        if AgreeOff B x z then u (restrictB B x) (restrictB B z) * v (restrictB B z) (restrictB B y) else 0 := by
      intro z
      by_cases hz : AgreeOff B x z
      · rw [ite_eq_left hz, ite_eq_left (hz.symm.trans hxy), ite_eq_left hz]
      · rw [ite_eq_right hz, ite_eq_right hz, zero_mul]
    rw [Finset.sum_congr rfl fun z _ => e z]
    exact sum_agreeOff B x (fun a => u (restrictB B x) a * v a (restrictB B y))
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : AgreeOff B x z
    · rw [ite_eq_right (fun hzy => hxy (hz.trans hzy)), mul_zero]
    · rw [ite_eq_right hz, zero_mul]

theorem embedRegion_one : embedRegion B (1 : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) = 1 := by
  ext x y
  simp only [embedRegion, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : AgreeOff B x y
  · by_cases h2 : restrictB B x = restrictB B y
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ((eq_iff_agreeOff_restrictB B).2 ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 ((eq_iff_agreeOff_restrictB B).1 h).2]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 ((eq_iff_agreeOff_restrictB B).1 h).1]

theorem conjTranspose_embedRegion (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :
    (embedRegion B u)ᴴ = embedRegion B uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, embedRegion, Matrix.of_apply]
  by_cases h : AgreeOff B x y
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h, star_zero]

theorem embedRegion_mem_unitary {u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ}
    (hu : u ∈ unitaryGroup (↥B → Fin q) ℂ) : embedRegion B u ∈ unitaryGroup (Reg n q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose, conjTranspose_embedRegion, embedRegion_mul,
    Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hu, embedRegion_one]

theorem continuous_embedRegion :
    Continuous fun u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ => embedRegion B u := by
  refine continuous_matrix fun x y => ?_
  show Continuous fun u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ =>
    if AgreeOff B x y then u (restrictB B x) (restrictB B y) else 0
  exact Continuous.if_const _ (continuous_id.matrix_elem _ _) continuous_const

/-- `u ↦ embedRegion B u` as a continuous homomorphism of unitary groups. -/
def regionRep : UG (↥B → Fin q) →ₜ* UG (Reg n q) where
  toFun u := ⟨embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ), embedRegion_mem_unitary B u.2⟩
  map_one' := Subtype.ext (embedRegion_one B)
  map_mul' u v := Subtype.ext (embedRegion_mul B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) v).symm
  continuous_toFun := ((continuous_embedRegion B).comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_regionRep (u : UG (↥B → Fin q)) :
    (regionRep B u : Matrix (Reg n q) (Reg n q) ℂ) = embedRegion B (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ) :=
  rfl

/-! ## A gate inside the region -/

variable {B}

/-- The gate `u` on the edge `e ⊆ B` as an operator on the sites of `B`. -/
def gateLocal (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (↥B → Fin q) (↥B → Fin q) ℂ :=
  Matrix.of fun a b => if ∀ k : ↥B, (k : Fin n) ≠ e.1.1 → (k : Fin n) ≠ e.1.2 → a k = b k then
    u (a ⟨e.1.1, h₁⟩, a ⟨e.1.2, h₂⟩) (b ⟨e.1.1, h₁⟩, b ⟨e.1.2, h₂⟩) else 0

theorem embedRegion_gateLocal (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : embedRegion B (gateLocal e h₁ h₂ u) = embedGate e u := by
  ext x y
  simp only [embedRegion, gateLocal, embedGate, Matrix.of_apply]
  have hiff : (AgreeOff B x y ∧ ∀ k : ↥B, (k : Fin n) ≠ e.1.1 → (k : Fin n) ≠ e.1.2 →
      restrictB B x k = restrictB B y k) ↔ ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k := by
    refine ⟨fun ⟨hA, hB⟩ k hk1 hk2 => ?_, fun h => ⟨fun k hk => h k (fun h' => hk (h' ▸ h₁))
      (fun h' => hk (h' ▸ h₂)), fun k hk1 hk2 => h k hk1 hk2⟩⟩
    by_cases hk : k ∈ B
    · exact hB ⟨k, hk⟩ hk1 hk2
    · exact hA k hk
  by_cases hA : AgreeOff B x y
  · rw [ite_eq_left hA]
    by_cases hB : ∀ k : ↥B, (k : Fin n) ≠ e.1.1 → (k : Fin n) ≠ e.1.2 → restrictB B x k = restrictB B y k
    · rw [ite_eq_left hB, ite_eq_left (hiff.1 ⟨hA, hB⟩)]
      rfl
    · rw [ite_eq_right hB, ite_eq_right fun h => hB (hiff.2 h).2]
  · rw [ite_eq_right hA, ite_eq_right fun h => hA (hiff.2 h).1]

theorem gateLocal_mem (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B)
    {u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ} (hu : u ∈ unitaryGroup (Fin q × Fin q) ℂ) :
    gateLocal e h₁ h₂ u ∈ unitaryGroup (↥B → Fin q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
  have hR : embedRegion B (gateLocal e h₁ h₂ u * (gateLocal e h₁ h₂ u)ᴴ) = embedRegion B 1 := by
    rw [← embedRegion_mul, ← conjTranspose_embedRegion, embedRegion_gateLocal, Mixed.conjTranspose_embedGate,
      Mixed.embedGate_mul, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hu, Mixed.embedGate_one,
      embedRegion_one]
  ext a b
  have h := congrArg (fun M => M (extendB B (fun _ => a ⟨e.1.1, h₁⟩) a) (extendB B (fun _ => a ⟨e.1.1, h₁⟩) b)) hR
  simp only [embedRegion_apply_extendB] at h
  exact h

/-- The gate `u` on `e ⊆ B` as a unitary on the sites of `B`. -/
def gateLocalU (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B) (u : UG (Fin q × Fin q)) : UG (↥B → Fin q) :=
  ⟨gateLocal e h₁ h₂ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), gateLocal_mem e h₁ h₂ u.2⟩

theorem regionRep_gateLocalU (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B) (u : UG (Fin q × Fin q)) :
    regionRep B (gateLocalU e h₁ h₂ u) = gateRep e u :=
  Subtype.ext (embedRegion_gateLocal e h₁ h₂ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))

/-! ### The region of the two endpoints of a gate -/

/-- A pair of values as a configuration of the two endpoints of `e`. -/
def edgeConf (q : ℕ) (e : Edge n) : (Fin q × Fin q) ≃ (↥({e.1.1, e.1.2} : Finset (Fin n)) → Fin q) where
  toFun p i := if i.1 = e.1.1 then p.1 else p.2
  invFun x := (x ⟨e.1.1, by simp⟩, x ⟨e.1.2, by simp⟩)
  left_inv p := by simp [e.2.symm]
  right_inv x := by
    funext ⟨i, hi⟩
    rcases Finset.mem_insert.1 hi with h | h
    · subst h; simp
    · have h' := Finset.mem_singleton.1 h
      subst h'; simp [e.2.symm]

/-- Every operator on the two endpoints of `e` is a gate on `e`. -/
theorem gateLocal_edgeConf {q : ℕ} (e : Edge n) (h₁ : e.1.1 ∈ ({e.1.1, e.1.2} : Finset (Fin n)))
    (h₂ : e.1.2 ∈ ({e.1.1, e.1.2} : Finset (Fin n)))
    (v : Matrix (↥({e.1.1, e.1.2} : Finset (Fin n)) → Fin q) (↥({e.1.1, e.1.2} : Finset (Fin n)) → Fin q) ℂ) :
    gateLocal e h₁ h₂ (Matrix.reindex (edgeConf q e).symm (edgeConf q e).symm v) = v := by
  ext a b
  have hab : ∀ k : ↥({e.1.1, e.1.2} : Finset (Fin n)), (k : Fin n) ≠ e.1.1 → (k : Fin n) ≠ e.1.2 →
      a k = b k := fun k h h' => by
    have := k.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  refine (ite_eq_left hab).trans ?_
  exact congrArg₂ v ((edgeConf q e).apply_symm_apply a) ((edgeConf q e).apply_symm_apply b)

end Embed

/-! ## The region twirl -/

section RegionCE

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (B : Finset (Fin n))

/-- The twirl `E_B X = ∫ (R(u_B) ⊗ 1) X (R(u_B) ⊗ 1)† du` over a Haar unitary `u` on the sites of `B`. -/
def regionCE : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ]
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  Rqc.groupTwirl (haar (↥B → Fin q)) ((parRepA p p' α).comp (regionRep B))

theorem isCondExp_regionCE : Rqc.IsCondExp (regionCE (q := q) p p' α B) :=
  Rqc.isCondExp_groupTwirl _ _

theorem regionCE_haarCE (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α B (haarCE p p' α Y) = haarCE p p' α Y := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  exact Rqc.inRepCommutant_groupTwirl (haar (Reg n q)) (parRepA p p' α) Y (regionRep B u)

/-- **The global twirl absorbs a region twirl**: `E (E_B X) = E X`. -/
theorem haarCE_regionCE (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    haarCE p p' α (regionCE p p' α B X) = haarCE p p' α X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_haarCE p p' α).trace_mul, (isCondExp_regionCE p p' α B).trace_mul, regionCE_haarCE,
    ← (isCondExp_haarCE p p' α).trace_mul]

variable {B}

/-- For an edge `e ⊆ B`, the gate twirl fixes the image of the region twirl: `E_e ∘ E_B = E_B`. -/
theorem gateCE_regionCE (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B)
    (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (regionCE p p' α B Y) = regionCE p p' α B Y := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have h := Rqc.inRepCommutant_groupTwirl (haar (↥B → Fin q)) ((parRepA p p' α).comp (regionRep B)) Y
    (gateLocalU e h₁ h₂ u)
  have e' : ((parRepA p p' α).comp (regionRep B) (gateLocalU e h₁ h₂ u) :
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      ((parRepA p p' α).comp (gateRep e) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
    simp only [ContinuousMonoidHom.comp_toFun, regionRep_gateLocalU]
  rw [e'] at h
  exact h

/-- For an edge `e ⊆ B`, the region twirl absorbs the gate twirl: `E_B ∘ E_e = E_B`. -/
theorem regionCE_gateCE (e : Edge n) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α B (gateCE p p' α e X) = regionCE p p' α B X := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro Y
  rw [(isCondExp_regionCE p p' α B).trace_mul, (isCondExp_gateCE p p' α e).trace_mul,
    gateCE_regionCE p p' α e h₁ h₂, ← (isCondExp_regionCE p p' α B).trace_mul]

end RegionCE

/-! ## Site-major order of the parallel register -/

section SiteMajor

variable (p p' : ℕ)

/-- The local alphabet of one site of the parallel register: its values in the `p` copies of `U` and the `p'`
copies of `Ū`. -/
abbrev Loc (q p p' : ℕ) := (Fin p → Fin q) × (Fin p' → Fin q)

/-- The site-major reindexing `PReg n q p p' ≃ (Fin n → Loc q p p')`: copy-major `x = (x₁, x₂)` with
`xᵢ : Fin n → Fin q` becomes the site-indexed family `k ↦ ((x₁ · k), (x₂ · k))`. -/
def siteMajor : PReg n q p p' ≃ (Fin n → Loc q p p') where
  toFun x k := (fun i => x.1 i k, fun j => x.2 j k)
  invFun y := (fun i k => (y k).1 i, fun j k => (y k).2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A two-site operator `v` on the sites `e` of a register with local alphabet `X`. For `X = Fin q` this is
`embedGate` (`embedGateL_eq_embedGate`). -/
def embedGateL {X : Type*} [DecidableEq X] (e : Edge n) (v : Matrix (X × X) (X × X) ℂ) : Matrix (Fin n → X) (Fin n → X) ℂ :=
  Matrix.of fun x y => if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k then v (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0

theorem embedGateL_eq_embedGate (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGateL e u = embedGate e u := rfl

/-- The two-site gate `u` acting on two sites of the parallel register: `u^{⊗p} ⊗ ū^{⊗p'}`, with copy `i` of the
pair of sites read from the `i`-th entries of the two local values. -/
def locRep (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    Matrix (Loc q p p' × Loc q p p') (Loc q p p' × Loc q p p') ℂ :=
  Matrix.of fun a b => (∏ i, u (a.1.1 i, a.2.1 i) (b.1.1 i, b.2.1 i)) *
    ∏ j, star (u (a.1.2 j, a.2.2 j) (b.1.2 j, b.2.2 j))

/-- **Site-major form of a gate on the parallel register**: in site-major order, `R(embedGate e u)` is the
two-site operator `locRep u` on the sites `e`. -/
theorem parRep_embedGate_siteMajor (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (parRep p p' (embedGate e u)).submatrix (siteMajor p p').symm (siteMajor p p').symm =
      embedGateL e (locRep p p' u) := by
  ext y y'
  simp only [Matrix.submatrix_apply, parRep, embedGate, embedGateL, locRep, Matrix.of_apply, siteMajor,
    Equiv.coe_fn_symm_mk]
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → y k = y' k
  · rw [ite_eq_left h]
    have h1 : ∀ i, ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → (y k).1 i = (y' k).1 i :=
      fun i k hk1 hk2 => by rw [h k hk1 hk2]
    have h2 : ∀ j, ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → (y k).2 j = (y' k).2 j :=
      fun j k hk1 hk2 => by rw [h k hk1 hk2]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => ite_eq_left (h1 i)
    · exact Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (h2 j)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨k, hk1, hk2, hk⟩ := h
    by_cases hc : (y k).1 = (y' k).1
    · have hc2 : (y k).2 ≠ (y' k).2 := fun h' => hk (Prod.ext hc h')
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hc2
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      rw [ite_eq_right (fun hall => hj (hall k hk1 hk2)), star_zero]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right fun hall => hi (hall k hk1 hk2))) _

end SiteMajor

/-! ## Region twirls of nested regions -/

section Nest

/-- A matrix on the sites of `R ⊆ R'` as a matrix on the sites of `R'` (identity on `R' \ R`). -/
def subLocal {R R' : Finset (Fin n)} (h : R ⊆ R') (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    Matrix (↥R' → Fin q) (↥R' → Fin q) ℂ :=
  Matrix.of fun a b => if ∀ k : ↥R', (k : Fin n) ∉ R → a k = b k then
    u (fun k => a ⟨k, h k.2⟩) (fun k => b ⟨k, h k.2⟩) else 0

theorem embedRegion_subLocal {R R' : Finset (Fin n)} (h : R ⊆ R') (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ) :
    embedRegion R' (subLocal h u) = embedRegion R u := by
  ext x y
  simp only [embedRegion, subLocal, Matrix.of_apply]
  have hiff : (AgreeOff R' x y ∧ ∀ k : ↥R', (k : Fin n) ∉ R → restrictB R' x k = restrictB R' y k) ↔
      AgreeOff R x y := by
    refine ⟨fun ⟨hA, hB⟩ k hk => ?_, fun hR => ⟨fun k hk => hR k fun h' => hk (h h'), fun k hk => hR k hk⟩⟩
    by_cases hk' : k ∈ R'
    · exact hB ⟨k, hk'⟩ hk
    · exact hA k hk'
  by_cases hA : AgreeOff R' x y
  · rw [ite_eq_left hA]
    by_cases hB : ∀ k : ↥R', (k : Fin n) ∉ R → restrictB R' x k = restrictB R' y k
    · rw [ite_eq_left hB, ite_eq_left (hiff.1 ⟨hA, hB⟩)]
      rfl
    · rw [ite_eq_right hB, ite_eq_right fun h' => hB (hiff.2 h').2]
  · rw [ite_eq_right hA, ite_eq_right fun h' => hA (hiff.2 h').1]

theorem subLocal_mem (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R')
    {u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ} (hu : u ∈ unitaryGroup (↥R → Fin q) ℂ) :
    subLocal h u ∈ unitaryGroup (↥R' → Fin q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_mul_conjTranspose]
  have hR : embedRegion R' (subLocal h u * (subLocal h u)ᴴ) = embedRegion R' 1 := by
    rw [← embedRegion_mul, ← conjTranspose_embedRegion, embedRegion_subLocal, conjTranspose_embedRegion,
      embedRegion_mul, Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hu, embedRegion_one, embedRegion_one]
  ext a b
  have h' := congrArg (fun M => M (extendB R' (fun _ => (⟨0, hq⟩ : Fin q)) a)
    (extendB R' (fun _ => (⟨0, hq⟩ : Fin q)) b)) hR
  simp only [embedRegion_apply_extendB] at h'
  exact h'

/-- A unitary on the sites of `R ⊆ R'` as a unitary on the sites of `R'`. -/
def subLocalU (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R') (u : UG (↥R → Fin q)) : UG (↥R' → Fin q) :=
  ⟨subLocal h (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ), subLocal_mem hq h u.2⟩

theorem regionRep_subLocalU (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R') (u : UG (↥R → Fin q)) :
    regionRep R' (subLocalU hq h u) = regionRep R u :=
  Subtype.ext (embedRegion_subLocal h (u : Matrix (↥R → Fin q) (↥R → Fin q) ℂ))

/-- A unitary on the sites of `S ⊆ T` is a unitary on the sites of `T`, for every `q`. -/
theorem exists_regionRep_eq_of_subset {S T : Finset (Fin n)} (hST : S ⊆ T) (u : UG (↥S → Fin q)) :
    ∃ v : UG (↥T → Fin q), regionRep T v = regionRep S u := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases T.eq_empty_or_nonempty with rfl | ⟨i, _⟩
    · obtain rfl := Finset.subset_empty.1 hST
      exact ⟨u, rfl⟩
    · have : IsEmpty (Reg n 0) := ⟨fun x => (x i).elim0⟩
      exact ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩
  · exact ⟨subLocalU hq hST u, regionRep_subLocalU hq hST u⟩

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Nesting of region twirls**: for `R ⊆ R'`, `E_R ∘ E_{R'} = E_{R'}`. -/
theorem regionCE_regionCE_of_subset (hq : 1 ≤ q) {R R' : Finset (Fin n)} (h : R ⊆ R')
    (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    regionCE p p' α R (regionCE p p' α R' Y) = regionCE p p' α R' Y := by
  refine Rqc.groupTwirl_of_inRepCommutant _ fun u => ?_
  have h' := Rqc.inRepCommutant_groupTwirl (haar (↥R' → Fin q)) ((parRepA p p' α).comp (regionRep R')) Y
    (subLocalU hq h u)
  have e' : ((parRepA p p' α).comp (regionRep R') (subLocalU hq h u) :
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      ((parRepA p p' α).comp (regionRep R) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
    simp only [ContinuousMonoidHom.comp_toFun, regionRep_subLocalU]
  rw [e'] at h'
  exact h'

end Nest

/-! ## All sites, and the complement of a region -/

section Univ

theorem agreeOff_iff_compl {R : Finset (Fin n)} {x y : Reg n q} :
    AgreeOff R x y ↔ restrictB Rᶜ x = restrictB Rᶜ y := by
  constructor
  · intro h
    exact funext fun i => h i.1 (Finset.mem_compl.1 i.2)
  · intro h s hs
    exact congrFun h ⟨s, Finset.mem_compl.2 hs⟩

/-- The global twirl is the region twirl over all sites. -/
theorem haarCE_eq_regionCE_univ (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    haarCE (n := n) (q := q) p p' α = regionCE p p' α Finset.univ := by
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range (haar (Reg n q)) (haar (↥(Finset.univ : Finset (Fin n)) →
    Fin q)) ?_ ?_ X
  · intro U
    let ψ : Reg n q ≃ (↥(Finset.univ : Finset (Fin n)) → Fin q) :=
      Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (Equiv.refl _)
    refine ⟨⟨Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ), Rqc.reindex_mem_unitary ψ U.2⟩, ?_⟩
    have hU : embedRegion Finset.univ (Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ)) =
        (U : Matrix (Reg n q) (Reg n q) ℂ) := by
      ext x y
      have hxy : AgreeOff (Finset.univ : Finset (Fin n)) x y := fun k hk => absurd (Finset.mem_univ k) hk
      simp only [embedRegion, Matrix.of_apply, hxy, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply]
      rfl
    show parRep p p' (U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (1 : Matrix α α ℂ) =
      parRep p p' (embedRegion Finset.univ (Matrix.reindex ψ ψ (U : Matrix (Reg n q) (Reg n q) ℂ))) ⊗ₖ
        (1 : Matrix α α ℂ)
    rw [hU]
  · intro u
    exact ⟨regionRep Finset.univ u, rfl⟩

end Univ

end StrongKDesign
