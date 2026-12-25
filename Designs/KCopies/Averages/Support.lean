import Designs.KCopies.Averages.IndependentSplit
import Designs.KCopies.Pairs.PairBridge
import Designs.KCopies.Step3RegionsToAll.Bisection

/-!
# Operators on a region of the parallel lattice register: supports

The region bridge `regionMixedEquiv B` numbers the configurations of a region `B` by an arbitrary
`regionFinEquiv B`, so nothing about two different regions can be read off from the `Fin d` objects
(`pairKerProj`, `mixedPermOp`, `pairOp`). This file gives the operators of the form "`A` on the copies of `B`,
identity elsewhere" a description by entries that does not mention the numbering, and derives from it the
commutation of operators on disjoint regions. The entries and products of the pair projectors `latPair` and of `latQ`
are in `Designs/KCopies/Pairs/PairSupport.lean`.

## Main definitions

* `AgreeOffP B z w`, `AgreeOnP B z w`: two configurations of `PReg n q p p' × α` agree off `B` (every copy, and
  the reference), respectively on `B` (every copy); `glueP B z z'` is `z` with the `B`-part of `z'`.
* `ActsOn B X`: the matrix `X` is of the form `A_B ⊗ 1` (its entries vanish unless the two configurations agree off
  `B`, and depend only on the `B`-parts). `FixesOn B Y`: `Y` is of the form `1_B ⊗ Z`.
* `locOp B A`: the operator `A` on the copies of the region `B`; `specOp B Z`: the operator `Z` on the spectator of
  `B` (the sites outside `B` and `α`).

## Main results

* `mul_apply_of_supp`, `mul_apply_of_supp'`: a product `X * Y` (`Y * X`) of a matrix supported on pairs that agree
  off `B` and one supported on pairs that agree on `B` has a single intermediate configuration.
* **`ActsOn.commute`**: `ActsOn B X → FixesOn B Y → Commute X Y`; `ActsOn.fixesOn_of_disjoint`,
  `ActsOn.commute_of_disjoint`; `ActsOn` is closed under `0`, `1`, `+`, `-`, `•`, finite sums and `1 - ·`.
* `locOp_apply`, `specOp_apply` (entries), `actsOn_locOp`, `fixesOn_specOp`, `locOp_mul`, `locOp_one`,
  `locOp_sum`, `locOp_mul_specOp`.
* `coe_latFwdRep_eq_locOp`, `coe_latConjRep_eq_locOp`, `coe_parRepA_regionRep_eq_locOp`: the representations of a
  region are `locOp`s; hence `actsOn_latFwdRep`, `actsOn_latConjRep`, `actsOn_parRepA_regionRep`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Configurations of one copy -/

section Config

theorem extendB_restrictB_of_mem (B : Finset (Fin n)) (x y : StrongDesign.Reg n q) {t : Fin n} (ht : t ∈ B) :
    extendB B x (restrictB B y) t = y t := by
  simp [extendB, restrictB, ht]

theorem extendB_of_not_mem (B : Finset (Fin n)) (x : StrongDesign.Reg n q) (a : ↥B → Fin q) {t : Fin n}
    (ht : t ∉ B) : extendB B x a t = x t := by
  simp [extendB, ht]

/-- A configuration that agrees with `x` off `B` and with `y` on `B` is `x` with the `B`-part of `y`. -/
theorem eq_extendB_of_agree {B : Finset (Fin n)} {x y u : StrongDesign.Reg n q} (hxu : AgreeOff B x u)
    (huy : ∀ t ∈ B, u t = y t) : u = extendB B x (restrictB B y) := by
  funext t
  by_cases ht : t ∈ B
  · rw [extendB_restrictB_of_mem B x y ht]
    exact huy t ht
  · rw [extendB_of_not_mem B x _ ht]
    exact (hxu t ht).symm

/-- If `x₁`, `y₁` agree on `B` and agree off `B` with `x`, `y`, then `x₁`, `y₁` agree wherever `x`, `y` do. -/
theorem eq_of_agreeOff_of_eq {B : Finset (Fin n)} {x y x₁ y₁ : StrongDesign.Reg n q}
    (h₁ : ∀ t ∈ B, x₁ t = y₁ t) (hx : AgreeOff B x x₁) (hy : AgreeOff B y y₁) {t : Fin n} (h : x t = y t) :
    x₁ t = y₁ t := by
  by_cases ht : t ∈ B
  · exact h₁ t ht
  · exact ((hx t ht).symm.trans h).trans (hy t ht)

/-- `x` with the `B₁`-part of `y` agrees with `y` off `B₂` iff `x` and `y` agree off `B₁ ∪ B₂`. -/
theorem agreeOff_extendB_restrictB_iff (B₁ B₂ : Finset (Fin n)) (x y : StrongDesign.Reg n q) :
    AgreeOff B₂ (extendB B₁ x (restrictB B₁ y)) y ↔ AgreeOff (B₁ ∪ B₂) x y := by
  constructor
  · intro h t ht
    rw [Finset.mem_union, not_or] at ht
    exact (extendB_of_not_mem B₁ x (restrictB B₁ y) ht.1).symm.trans (h t ht.2)
  · intro h t ht
    by_cases h1 : t ∈ B₁
    · exact extendB_restrictB_of_mem B₁ x y h1
    · rw [extendB_of_not_mem B₁ x _ h1]
      exact h t (by rw [Finset.mem_union, not_or]; exact ⟨h1, ht⟩)

end Config

/-! ## Agreement of configurations of the parallel register -/

section Agree

variable (p p' : ℕ) (α : Type*)

/-- `z` and `w` agree off the region `B` in every copy, and have the same reference. -/
def AgreeOffP (B : Finset (Fin n)) (z w : PReg n q p p' × α) : Prop :=
  (∀ i, AgreeOff B (z.1.1 i) (w.1.1 i)) ∧ (∀ j, AgreeOff B (z.1.2 j) (w.1.2 j)) ∧ z.2 = w.2

/-- `z` and `w` agree on the region `B` in every copy. -/
def AgreeOnP (B : Finset (Fin n)) (z w : PReg n q p p' × α) : Prop :=
  (∀ i, ∀ t ∈ B, z.1.1 i t = w.1.1 i t) ∧ (∀ j, ∀ t ∈ B, z.1.2 j t = w.1.2 j t)

instance instDecidableAgreeOnP (B : Finset (Fin n)) (z w : PReg n q p p' × α) :
    Decidable (AgreeOnP p p' α B z w) := by
  unfold AgreeOnP; infer_instance

/-- `z` with the `B`-part of every copy replaced by that of `z'`. -/
def glueP (B : Finset (Fin n)) (z z' : PReg n q p p' × α) : PReg n q p p' × α :=
  ((fun i => extendB B (z.1.1 i) (restrictB B (z'.1.1 i)),
    fun j => extendB B (z.1.2 j) (restrictB B (z'.1.2 j))), z.2)

variable {p p' α}

theorem AgreeOffP.refl (B : Finset (Fin n)) (z : PReg n q p p' × α) : AgreeOffP p p' α B z z :=
  ⟨fun _ => AgreeOff.refl _, fun _ => AgreeOff.refl _, rfl⟩

theorem AgreeOffP.symm {B : Finset (Fin n)} {z w : PReg n q p p' × α} (h : AgreeOffP p p' α B z w) :
    AgreeOffP p p' α B w z :=
  ⟨fun i => (h.1 i).symm, fun j => (h.2.1 j).symm, h.2.2.symm⟩

theorem AgreeOnP.refl (B : Finset (Fin n)) (z : PReg n q p p' × α) : AgreeOnP p p' α B z z :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem AgreeOnP.symm {B : Finset (Fin n)} {z w : PReg n q p p' × α} (h : AgreeOnP p p' α B z w) :
    AgreeOnP p p' α B w z :=
  ⟨fun i t ht => (h.1 i t ht).symm, fun j t ht => (h.2 j t ht).symm⟩

/-- Configurations that agree off `B₁` agree on every region disjoint from `B₁`. -/
theorem AgreeOffP.agreeOnP_of_disjoint {B₁ B₂ : Finset (Fin n)} {z w : PReg n q p p' × α}
    (h : AgreeOffP p p' α B₁ z w) (hd : Disjoint B₁ B₂) : AgreeOnP p p' α B₂ z w :=
  ⟨fun i t ht => h.1 i t (Finset.disjoint_right.1 hd ht), fun j t ht => h.2.1 j t (Finset.disjoint_right.1 hd ht)⟩

/-- Agreement off `B₁` is transported along a change of the pair that keeps the parts off `B₂` and ends in a
pair that agrees on `B₂`. -/
theorem AgreeOffP.transfer {B₁ B₂ : Finset (Fin n)} {w z' w₁ z₁' : PReg n q p p' × α}
    (ha : AgreeOffP p p' α B₁ w z') (h₁ : AgreeOnP p p' α B₂ w₁ z₁') (hw : AgreeOffP p p' α B₂ w w₁)
    (hz : AgreeOffP p p' α B₂ z' z₁') : AgreeOffP p p' α B₁ w₁ z₁' :=
  ⟨fun i t ht => eq_of_agreeOff_of_eq (h₁.1 i) (hw.1 i) (hz.1 i) (ha.1 i t ht),
    fun j t ht => eq_of_agreeOff_of_eq (h₁.2 j) (hw.2.1 j) (hz.2.1 j) (ha.2.1 j t ht),
    (hw.2.2.symm.trans ha.2.2).trans hz.2.2⟩

theorem agreeOffP_glueP (B : Finset (Fin n)) (z z' : PReg n q p p' × α) :
    AgreeOffP p p' α B z (glueP p p' α B z z') :=
  ⟨fun i => agreeOff_extendB B (z.1.1 i) (restrictB B (z'.1.1 i)),
    fun j => agreeOff_extendB B (z.1.2 j) (restrictB B (z'.1.2 j)), rfl⟩

theorem agreeOnP_glueP (B : Finset (Fin n)) (z z' : PReg n q p p' × α) :
    AgreeOnP p p' α B (glueP p p' α B z z') z' :=
  ⟨fun i _ ht => extendB_restrictB_of_mem B (z.1.1 i) (z'.1.1 i) ht,
    fun j _ ht => extendB_restrictB_of_mem B (z.1.2 j) (z'.1.2 j) ht⟩

/-- The configuration that agrees with `z` off `B` and with `z'` on `B` is `glueP B z z'`. -/
theorem eq_glueP {B : Finset (Fin n)} {z z' w : PReg n q p p' × α} (h1 : AgreeOffP p p' α B z w)
    (h2 : AgreeOnP p p' α B w z') : w = glueP p p' α B z z' :=
  Prod.ext (Prod.ext (funext fun i => eq_extendB_of_agree (h1.1 i) (h2.1 i))
    (funext fun j => eq_extendB_of_agree (h1.2.1 j) (h2.2 j))) h1.2.2.symm

/-- `glueP B₁ z z'` agrees with `z'` off `B₂` iff `z` and `z'` agree off `B₁ ∪ B₂`. -/
theorem agreeOffP_glueP_iff (B₁ B₂ : Finset (Fin n)) (z z' : PReg n q p p' × α) :
    AgreeOffP p p' α B₂ (glueP p p' α B₁ z z') z' ↔ AgreeOffP p p' α (B₁ ∪ B₂) z z' :=
  ⟨fun h => ⟨fun i => (agreeOff_extendB_restrictB_iff B₁ B₂ (z.1.1 i) (z'.1.1 i)).1 (h.1 i),
      fun j => (agreeOff_extendB_restrictB_iff B₁ B₂ (z.1.2 j) (z'.1.2 j)).1 (h.2.1 j), h.2.2⟩,
    fun h => ⟨fun i => (agreeOff_extendB_restrictB_iff B₁ B₂ (z.1.1 i) (z'.1.1 i)).2 (h.1 i),
      fun j => (agreeOff_extendB_restrictB_iff B₁ B₂ (z.1.2 j) (z'.1.2 j)).2 (h.2.1 j), h.2.2⟩⟩

/-- The spectator parts of two configurations in the region relabelling agree iff the configurations agree off
the region. -/
theorem regionEquiv_snd_eq_iff (B : Finset (Fin n)) {h : ℕ} (φ : (↥B → Fin q) ≃ Fin h)
    (z w : PReg n q p p' × α) :
    (regionEquiv B φ z).2 = (regionEquiv B φ w).2 ↔ AgreeOffP p p' α B z w := by
  rw [regionEquiv_apply, regionEquiv_apply]
  constructor
  · intro hzw
    exact ⟨(agreeOff_all_iff B z.1.1 w.1.1).2 (congrArg (fun t : RegionSpec q B p p' α => t.1.1) hzw),
      (agreeOff_all_iff B z.1.2 w.1.2).2 (congrArg (fun t : RegionSpec q B p p' α => t.1.2) hzw),
      congrArg (fun t : RegionSpec q B p p' α => t.2) hzw⟩
  · intro hzw
    exact Prod.ext (Prod.ext ((agreeOff_all_iff B z.1.1 w.1.1).1 hzw.1)
      ((agreeOff_all_iff B z.1.2 w.1.2).1 hzw.2.1)) hzw.2.2

/-- The region parts of two configurations in the region relabelling agree iff the configurations agree on the
region. -/
theorem regionEquiv_fst_eq_iff (B : Finset (Fin n)) {h : ℕ} (φ : (↥B → Fin q) ≃ Fin h)
    (z w : PReg n q p p' × α) :
    (regionEquiv B φ z).1 = (regionEquiv B φ w).1 ↔ AgreeOnP p p' α B z w := by
  have hB : ∀ u v : StrongDesign.Reg n q, φ (restrictB B u) = φ (restrictB B v) ↔ ∀ t ∈ B, u t = v t :=
    fun u v => by
      rw [φ.apply_eq_iff_eq]
      simp only [restrictB, funext_iff, Subtype.forall]
  rw [regionEquiv_apply, regionEquiv_apply]
  constructor
  · intro hzw
    exact ⟨fun i => (hB (z.1.1 i) (w.1.1 i)).1 (congrFun (congrArg Prod.fst hzw) i),
      fun j => (hB (z.1.2 j) (w.1.2 j)).1 (congrFun (congrArg Prod.snd hzw) j)⟩
  · intro hzw
    exact Prod.ext (funext fun i => (hB (z.1.1 i) (w.1.1 i)).2 (hzw.1 i))
      (funext fun j => (hB (z.1.2 j) (w.1.2 j)).2 (hzw.2 j))

theorem regionMixedEquiv_snd_eq_iff (B : Finset (Fin n)) (z w : PReg n q p p' × α) :
    (regionMixedEquiv B p p' α z).2 = (regionMixedEquiv B p p' α w).2 ↔ AgreeOffP p p' α B z w :=
  regionEquiv_snd_eq_iff B (regionFinEquiv B) z w

theorem regionMixedEquiv_fst_eq_iff (B : Finset (Fin n)) (z w : PReg n q p p' × α) :
    (regionMixedEquiv B p p' α z).1 = (regionMixedEquiv B p p' α w).1 ↔ AgreeOnP p p' α B z w :=
  regionEquiv_fst_eq_iff B (regionFinEquiv B) z w

end Agree

/-! ## Operators that act on a region, operators that fix a region -/

section Supp

variable (p p' : ℕ) (α : Type*)

/-- `X` is of the form `A_B ⊗ 1`: its entries vanish unless the two configurations agree off `B` (and in the
reference), and they depend only on the `B`-parts of the two configurations. -/
structure ActsOn (B : Finset (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : Prop where
  supp : ∀ z w, X z w ≠ 0 → AgreeOffP p p' α B z w
  dep : ∀ z w z₁ w₁, AgreeOffP p p' α B z w → AgreeOffP p p' α B z₁ w₁ → AgreeOnP p p' α B z z₁ →
    AgreeOnP p p' α B w w₁ → X z w = X z₁ w₁

/-- `Y` is of the form `1_B ⊗ Z`: its entries vanish unless the two configurations agree on `B`, and they depend
only on the parts off `B` (and the reference) of the two configurations. -/
structure FixesOn (B : Finset (Fin n)) (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : Prop where
  supp : ∀ w z', Y w z' ≠ 0 → AgreeOnP p p' α B w z'
  dep : ∀ w z' w₁ z₁', AgreeOnP p p' α B w z' → AgreeOnP p p' α B w₁ z₁' → AgreeOffP p p' α B w w₁ →
    AgreeOffP p p' α B z' z₁' → Y w z' = Y w₁ z₁'

/-- An operator on the spectator of `B` (the sites outside `B` and `α`). -/
def specOp (B : Finset (Fin n)) (Z : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  ((1 : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) ⊗ₖ
    Z).submatrix (regionMixedEquiv B p p' α) (regionMixedEquiv B p p' α)

theorem specOp_apply_eq_mul (B : Finset (Fin n)) (Z : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ)
    (z w : PReg n q p p' × α) :
    specOp p p' α B Z z w =
      (1 : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ)
          (regionMixedEquiv B p p' α z).1 (regionMixedEquiv B p p' α w).1 *
        Z (regionMixedEquiv B p p' α z).2 (regionMixedEquiv B p p' α w).2 :=
  rfl

/-- The entries of `specOp B Z`. -/
theorem specOp_apply (B : Finset (Fin n)) (Z : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ)
    (z w : PReg n q p p' × α) :
    specOp p p' α B Z z w = if AgreeOnP p p' α B z w then
      Z (regionMixedEquiv B p p' α z).2 (regionMixedEquiv B p p' α w).2 else 0 := by
  rw [specOp_apply_eq_mul, Matrix.one_apply]
  by_cases h : AgreeOnP p p' α B z w
  · rw [ite_eq_left h, ite_eq_left ((regionMixedEquiv_fst_eq_iff B z w).2 h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (mt (regionMixedEquiv_fst_eq_iff B z w).1 h), zero_mul]

/-- `specOp B Z` is of the form `1_B ⊗ Z`. -/
theorem fixesOn_specOp (B : Finset (Fin n)) (Z : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ) :
    FixesOn p p' α B (specOp p p' α B Z) where
  supp w z' h := by
    by_contra hn
    exact h (by rw [specOp_apply, ite_eq_right hn])
  dep w z' w₁ z₁' h h₁ hw hz := by
    rw [specOp_apply, specOp_apply, ite_eq_left h, ite_eq_left h₁, (regionMixedEquiv_snd_eq_iff B w w₁).2 hw,
      (regionMixedEquiv_snd_eq_iff B z' z₁').2 hz]

variable {p p' α}

theorem ActsOn.eq_zero {B : Finset (Fin n)} {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) {z w : PReg n q p p' × α} (h : ¬AgreeOffP p p' α B z w) : X z w = 0 := by
  by_contra h0
  exact h (hX.supp z w h0)

theorem FixesOn.eq_zero {B : Finset (Fin n)} {Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hY : FixesOn p p' α B Y) {w z' : PReg n q p p' × α} (h : ¬AgreeOnP p p' α B w z') : Y w z' = 0 := by
  by_contra h0
  exact h (hY.supp w z' h0)

/-- An operator that acts on `B₁` fixes every region disjoint from `B₁`. -/
theorem ActsOn.fixesOn_of_disjoint {B₁ B₂ : Finset (Fin n)} (hd : Disjoint B₁ B₂)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : ActsOn p p' α B₁ X) :
    FixesOn p p' α B₂ X where
  supp w z' h := (hX.supp w z' h).agreeOnP_of_disjoint hd
  dep w z' w₁ z₁' h h₁ hw hz := by
    by_cases ha : AgreeOffP p p' α B₁ w z'
    · exact hX.dep w z' w₁ z₁' ha (ha.transfer h₁ hw hz) (hw.agreeOnP_of_disjoint hd.symm)
        (hz.agreeOnP_of_disjoint hd.symm)
    · have ha₁ : ¬AgreeOffP p p' α B₁ w₁ z₁' := fun h' => ha (h'.transfer h hw.symm hz.symm)
      rw [hX.eq_zero ha, hX.eq_zero ha₁]

variable (p p' α) in
theorem actsOn_zero (B : Finset (Fin n)) :
    ActsOn p p' α B (0 : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) where
  supp z w h := (h (Matrix.zero_apply z w)).elim
  dep _ _ _ _ _ _ _ _ := rfl

theorem ActsOn.add {B : Finset (Fin n)} {X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) (hY : ActsOn p p' α B Y) : ActsOn p p' α B (X + Y) where
  supp z w h := by
    by_contra hn
    exact h (by rw [Matrix.add_apply, hX.eq_zero hn, hY.eq_zero hn, add_zero])
  dep z w z₁ w₁ h h₁ hz hw := by
    rw [Matrix.add_apply, Matrix.add_apply, hX.dep z w z₁ w₁ h h₁ hz hw, hY.dep z w z₁ w₁ h h₁ hz hw]

theorem ActsOn.smul {B : Finset (Fin n)} {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) (c : ℂ) : ActsOn p p' α B (c • X) where
  supp z w h := hX.supp z w fun h0 => h (by rw [Matrix.smul_apply, h0, smul_zero])
  dep z w z₁ w₁ h h₁ hz hw := by
    rw [Matrix.smul_apply, Matrix.smul_apply, hX.dep z w z₁ w₁ h h₁ hz hw]

theorem ActsOn.neg {B : Finset (Fin n)} {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) : ActsOn p p' α B (-X) where
  supp z w h := hX.supp z w fun h0 => h (by rw [Matrix.neg_apply, h0, neg_zero])
  dep z w z₁ w₁ h h₁ hz hw := by
    rw [Matrix.neg_apply, Matrix.neg_apply, hX.dep z w z₁ w₁ h h₁ hz hw]

theorem ActsOn.sub {B : Finset (Fin n)} {X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) (hY : ActsOn p p' α B Y) : ActsOn p p' α B (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

theorem ActsOn.sum {B : Finset (Fin n)} {ι : Type*} (s : Finset ι)
    {X : ι → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : ∀ c ∈ s, ActsOn p p' α B (X c)) :
    ActsOn p p' α B (∑ c ∈ s, X c) :=
  Finset.sum_induction X (ActsOn p p' α B) (fun _ _ h h' => h.add h') (actsOn_zero p p' α B) hX

end Supp

/-! ## Products with a single intermediate configuration, commutation -/

section Mul

variable {p p' : ℕ} {α : Type*} [Fintype α]

/-- The one entrywise computation: if `X` is supported on pairs that agree off `B` and `Y` on pairs that agree on
`B`, the product `X * Y` has a single intermediate configuration, `z` with the `B`-part of `z'`. -/
theorem mul_apply_of_supp {B : Finset (Fin n)} {X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ∀ z w, X z w ≠ 0 → AgreeOffP p p' α B z w) (hY : ∀ w z', Y w z' ≠ 0 → AgreeOnP p p' α B w z')
    (z z' : PReg n q p p' × α) :
    (X * Y) z z' = X z (glueP p p' α B z z') * Y (glueP p p' α B z z') z' := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single (glueP p p' α B z z') (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ _) h)
  by_contra h0
  exact hw (eq_glueP (hX z w (left_ne_zero_of_mul h0)) (hY w z' (right_ne_zero_of_mul h0)))

/-- The mirror of `mul_apply_of_supp`: the product `Y * X` has a single intermediate configuration, `z'` with
the `B`-part of `z`. -/
theorem mul_apply_of_supp' {B : Finset (Fin n)} {X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ∀ z w, X z w ≠ 0 → AgreeOffP p p' α B z w) (hY : ∀ w z', Y w z' ≠ 0 → AgreeOnP p p' α B w z')
    (z z' : PReg n q p p' × α) :
    (Y * X) z z' = Y z (glueP p p' α B z' z) * X (glueP p p' α B z' z) z' := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single (glueP p p' α B z' z) (fun w _ hw => ?_) (fun h => absurd (Finset.mem_univ _) h)
  by_contra h0
  exact hw (eq_glueP (hX w z' (right_ne_zero_of_mul h0)).symm (hY z w (left_ne_zero_of_mul h0)).symm)

/-- **An operator on `B` commutes with an operator that fixes `B`.** -/
theorem ActsOn.commute {B : Finset (Fin n)} {X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) (hY : FixesOn p p' α B Y) : Commute X Y := by
  show X * Y = Y * X
  ext z z'
  rw [mul_apply_of_supp hX.supp hY.supp z z', mul_apply_of_supp' hX.supp hY.supp z z',
    hX.dep z (glueP p p' α B z z') (glueP p p' α B z' z) z' (agreeOffP_glueP B z z')
      (agreeOffP_glueP B z' z).symm (agreeOnP_glueP B z' z).symm (agreeOnP_glueP B z z'),
    hY.dep (glueP p p' α B z z') z' z (glueP p p' α B z' z) (agreeOnP_glueP B z z')
      (agreeOnP_glueP B z' z).symm (agreeOffP_glueP B z z').symm (agreeOffP_glueP B z' z)]
  exact mul_comm _ _

/-- Operators on disjoint regions commute. -/
theorem ActsOn.commute_of_disjoint {B₁ B₂ : Finset (Fin n)} (hd : Disjoint B₁ B₂)
    {X Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : ActsOn p p' α B₁ X)
    (hY : ActsOn p p' α B₂ Y) : Commute X Y :=
  hX.commute (hY.fixesOn_of_disjoint hd.symm)

end Mul

/-! ## Operators on the copies of a region -/

section LocOp

variable (p p' : ℕ) (α : Type*) [DecidableEq α]

instance instDecidableAgreeOffP (B : Finset (Fin n)) (z w : PReg n q p p' × α) :
    Decidable (AgreeOffP p p' α B z w) := by
  unfold AgreeOffP; infer_instance

/-- An operator on the copies of the region `B` (identity on the other sites and on `α`). -/
def locOp (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  (A ⊗ₖ (1 : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ)).submatrix
    (regionMixedEquiv B p p' α) (regionMixedEquiv B p p' α)

theorem locOp_apply_eq_mul (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ)
    (z w : PReg n q p p' × α) :
    locOp p p' α B A z w = A (regionMixedEquiv B p p' α z).1 (regionMixedEquiv B p p' α w).1 *
      (1 : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ) (regionMixedEquiv B p p' α z).2
        (regionMixedEquiv B p p' α w).2 :=
  rfl

/-- The entries of `locOp B A`. -/
theorem locOp_apply (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ)
    (z w : PReg n q p p' × α) :
    locOp p p' α B A z w = if AgreeOffP p p' α B z w then
      A (regionMixedEquiv B p p' α z).1 (regionMixedEquiv B p p' α w).1 else 0 := by
  rw [locOp_apply_eq_mul, Matrix.one_apply]
  by_cases h : AgreeOffP p p' α B z w
  · rw [ite_eq_left h, ite_eq_left ((regionMixedEquiv_snd_eq_iff B z w).2 h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt (regionMixedEquiv_snd_eq_iff B z w).1 h), mul_zero]

/-- `locOp B A` is of the form `A_B ⊗ 1`. -/
theorem actsOn_locOp (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    ActsOn p p' α B (locOp p p' α B A) where
  supp z w h := by
    by_contra hn
    exact h (by rw [locOp_apply, ite_eq_right hn])
  dep z w z₁ w₁ h h₁ hz hw := by
    rw [locOp_apply, locOp_apply, ite_eq_left h, ite_eq_left h₁, (regionMixedEquiv_fst_eq_iff B z z₁).2 hz,
      (regionMixedEquiv_fst_eq_iff B w w₁).2 hw]

theorem locOp_zero (B : Finset (Fin n)) : locOp (q := q) p p' α B 0 = 0 := by
  ext z w
  simp only [locOp_apply_eq_mul, Matrix.zero_apply, zero_mul]

theorem locOp_sum (B : Finset (Fin n)) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    locOp p p' α B (∑ c ∈ s, f c) = ∑ c ∈ s, locOp p p' α B (f c) := by
  ext z w
  simp only [locOp_apply_eq_mul, Matrix.sum_apply, Finset.sum_mul]

theorem locOp_one (B : Finset (Fin n)) : locOp (q := q) p p' α B 1 = 1 := by
  unfold locOp
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem actsOn_one (B : Finset (Fin n)) :
    ActsOn p p' α B (1 : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
  have h := actsOn_locOp (q := q) p p' α B 1
  rwa [locOp_one] at h

variable {p p' α}

theorem ActsOn.one_sub {B : Finset (Fin n)} {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : ActsOn p p' α B X) : ActsOn p p' α B (1 - X) :=
  (actsOn_one p p' α B).sub hX

end LocOp

/-! ## Products of region operators; the existing operators of a region as `locOp` -/

section LocOpMul

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem locOp_mul (B : Finset (Fin n))
    (A A' : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ) :
    locOp p p' α B (A * A') = locOp p p' α B A * locOp p p' α B A' := by
  unfold locOp
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `(A on B) · (Z on the spectator of B)` is `A ⊗ Z` in the region relabelling. -/
theorem locOp_mul_specOp (B : Finset (Fin n))
    (A : Matrix (Idx (q ^ B.card) p × Idx (q ^ B.card) p') (Idx (q ^ B.card) p × Idx (q ^ B.card) p') ℂ)
    (Z : Matrix (RegionSpec q B p p' α) (RegionSpec q B p p' α) ℂ) :
    locOp p p' α B A * specOp p p' α B Z =
      (A ⊗ₖ Z).submatrix (regionMixedEquiv B p p' α) (regionMixedEquiv B p p' α) := by
  unfold locOp specOp
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The forward unitary of the region `B` is a `locOp`: `ũ^{⊗p} ⊗ 1`, `ũ = reindex u`. -/
theorem coe_latFwdRep_eq_locOp (B : Finset (Fin n)) (u : UG (↥B → Fin q)) :
    (latFwdRep p p' α B u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      locOp p p' α B
        (tpow p (Matrix.reindex (regionFinEquiv B) (regionFinEquiv B) (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ
          (1 : Matrix (Idx (q ^ B.card) p') (Idx (q ^ B.card) p') ℂ)) :=
  (coe_latFwdRep p p' α B u).trans
    (fwd_embedRegion_kron_one B p p' α (regionFinEquiv B) (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))

/-- The conjugate unitary of the region `B` is a `locOp`: `1 ⊗ conj ṽ^{⊗p'}`, `ṽ = reindex v`. -/
theorem coe_latConjRep_eq_locOp (B : Finset (Fin n)) (v : UG (↥B → Fin q)) :
    (latConjRep p p' α B v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      locOp p p' α B ((1 : Matrix (Idx (q ^ B.card) p) (Idx (q ^ B.card) p) ℂ) ⊗ₖ
        (tpow p' (Matrix.reindex (regionFinEquiv B) (regionFinEquiv B)
          (v : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))).map (starRingEnd ℂ)) :=
  (coe_latConjRep p p' α B v).trans
    (conj_embedRegion_kron_one B p p' α (regionFinEquiv B) (v : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))

/-- The mixed unitary `R(u_B) ⊗ 1` of the region `B` is a `locOp`: `ũ^{⊗p} ⊗ conj ũ^{⊗p'}`, `ũ = reindex u`. -/
theorem coe_parRepA_regionRep_eq_locOp (B : Finset (Fin n)) (u : UG (↥B → Fin q)) :
    (((parRepA p p' α).comp (regionRep B)) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      locOp p p' α B
        (tpow p (Matrix.reindex (regionFinEquiv B) (regionFinEquiv B) (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)) ⊗ₖ
          (tpow p' (Matrix.reindex (regionFinEquiv B) (regionFinEquiv B)
            (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ))).map (starRingEnd ℂ)) :=
  parRep_embedRegion_kron_one B p p' α (regionFinEquiv B) (u : Matrix (↥B → Fin q) (↥B → Fin q) ℂ)

theorem actsOn_latFwdRep (B : Finset (Fin n)) (u : UG (↥B → Fin q)) :
    ActsOn p p' α B (latFwdRep p p' α B u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
  rw [coe_latFwdRep_eq_locOp]
  exact actsOn_locOp p p' α B _

theorem actsOn_latConjRep (B : Finset (Fin n)) (v : UG (↥B → Fin q)) :
    ActsOn p p' α B (latConjRep p p' α B v : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
  rw [coe_latConjRep_eq_locOp]
  exact actsOn_locOp p p' α B _

theorem actsOn_parRepA_regionRep (B : Finset (Fin n)) (u : UG (↥B → Fin q)) :
    ActsOn p p' α B
      (((parRepA p p' α).comp (regionRep B)) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) := by
  rw [coe_parRepA_regionRep_eq_locOp]
  exact actsOn_locOp p p' α B _

end LocOpMul

end StrongKDesign

end
