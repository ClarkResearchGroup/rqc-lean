import Designs.KCopies.Averages.Support

/-!
# Pair projections as operators on a region

The operators `latQ B` ("no pair on `B`") and `latPair α B i j` (the pair projection `Ω^{ij}_B`) have the form "`A` on
the copies of `B`, identity elsewhere" (`locOp`, `ActsOn`; `Designs/KCopies/Averages/Support.lean`).

## Main definitions

* `latQ B = regionPairKerProj (regionMixedEquiv B)`.
* `PairOn B i j z z'`: the conditions on the sites of `B` under which `Ω^{ij}_B` has a nonzero entry.

## Main results

* `latQ_eq_locOp`, `actsOn_latQ`, `latPair_eq_locOp`, `actsOn_latPair`: both act on the copies of `B` only.
* `latPair_apply_pairOn`: the entries of `Ω^{ij}_B`.
* `latPair_mul_of_disjoint`: `Ω^{ij}_{B₁} Ω^{ij}_{B₂} = Ω^{ij}_{B₁ ∪ B₂}` for disjoint regions; `latPair_empty`:
  `Ω^{ij}_∅ = 1`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## The projection onto "no pair on `B`" -/

section LocOpMul

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `Q_B`: the projector onto "no pair on the region `B`". -/
abbrev latQ (B : Finset (Fin n)) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  regionPairKerProj (regionMixedEquiv (q := q) B p p' α)

theorem latQ_eq_locOp (B : Finset (Fin n)) :
    latQ (q := q) p p' α B = locOp p p' α B (pairKerProj (q ^ B.card) p p') :=
  rfl

theorem actsOn_latQ (B : Finset (Fin n)) : ActsOn p p' α B (latQ (q := q) p p' α B) :=
  actsOn_locOp p p' α B (pairKerProj (q ^ B.card) p p')

end LocOpMul

/-! ## The pair projectors of a region -/

section PairOn

variable {r r' : ℕ} {α : Type*}

/-- The conditions on the sites of `B` under which `Ω^{ij}_B` has a nonzero entry at `(z, z')`: the copies `i`
and `j` agree on `B` in `z` and in `z'`, and the other copies of `z` and `z'` agree on `B`. -/
def PairOn (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (z z' : PReg n q (r + 1) (r' + 1) × α) : Prop :=
  (∀ t ∈ B, z.1.1 i t = z.1.2 j t) ∧ (∀ t ∈ B, z'.1.1 i t = z'.1.2 j t) ∧
    (∀ m, m ≠ i → ∀ t ∈ B, z.1.1 m t = z'.1.1 m t) ∧ (∀ l, l ≠ j → ∀ t ∈ B, z.1.2 l t = z'.1.2 l t)

instance instDecidablePairOn (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (z z' : PReg n q (r + 1) (r' + 1) × α) : Decidable (PairOn B i j z z') := by
  unfold PairOn; infer_instance

theorem PairOn.mono {B S : Finset (Fin n)} {i : Fin (r + 1)} {j : Fin (r' + 1)}
    {z z' : PReg n q (r + 1) (r' + 1) × α} (h : PairOn S i j z z') (hBS : B ⊆ S) : PairOn B i j z z' :=
  ⟨fun t ht => h.1 t (hBS ht), fun t ht => h.2.1 t (hBS ht), fun m hm t ht => h.2.2.1 m hm t (hBS ht),
    fun l hl t ht => h.2.2.2 l hl t (hBS ht)⟩

/-- `PairOn B` depends only on the `B`-parts of the two configurations. -/
theorem PairOn.of_agreeOnP {B : Finset (Fin n)} {i : Fin (r + 1)} {j : Fin (r' + 1)}
    {z w z₁ w₁ : PReg n q (r + 1) (r' + 1) × α} (h : PairOn B i j z w)
    (hz : AgreeOnP (r + 1) (r' + 1) α B z z₁) (hw : AgreeOnP (r + 1) (r' + 1) α B w w₁) :
    PairOn B i j z₁ w₁ :=
  ⟨fun t ht => (hz.1 i t ht).symm.trans ((h.1 t ht).trans (hz.2 j t ht)),
    fun t ht => (hw.1 i t ht).symm.trans ((h.2.1 t ht).trans (hw.2 j t ht)),
    fun m hm t ht => (hz.1 m t ht).symm.trans ((h.2.2.1 m hm t ht).trans (hw.1 m t ht)),
    fun l hl t ht => (hz.2 l t ht).symm.trans ((h.2.2.2 l hl t ht).trans (hw.2 l t ht))⟩

theorem pairOn_union (B₁ B₂ : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (z z' : PReg n q (r + 1) (r' + 1) × α) :
    PairOn (B₁ ∪ B₂) i j z z' ↔ PairOn B₁ i j z z' ∧ PairOn B₂ i j z z' := by
  constructor
  · intro h
    exact ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun m hm t ht => ?_, fun l hl t ht => ?_⟩
    · rcases Finset.mem_union.1 ht with hb | hb
      · exact h1.1 t hb
      · exact h2.1 t hb
    · rcases Finset.mem_union.1 ht with hb | hb
      · exact h1.2.1 t hb
      · exact h2.2.1 t hb
    · rcases Finset.mem_union.1 ht with hb | hb
      · exact h1.2.2.1 m hm t hb
      · exact h2.2.2.1 m hm t hb
    · rcases Finset.mem_union.1 ht with hb | hb
      · exact h1.2.2.2 l hl t hb
      · exact h2.2.2.2 l hl t hb

/-- The conditions for a nonzero entry of `Ω^{ij}_{B₁} Ω^{ij}_{B₂}` (with the intermediate configuration
`glueP B₁ z z'`) are those of `Ω^{ij}_{B₁ ∪ B₂}`, for disjoint `B₁`, `B₂`. -/
theorem pairOn_glueP_iff {B₁ B₂ : Finset (Fin n)} (hd : Disjoint B₁ B₂) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (z z' : PReg n q (r + 1) (r' + 1) × α) :
    ((PairOn B₁ i j z (glueP (r + 1) (r' + 1) α B₁ z z') ∧
          AgreeOffP (r + 1) (r' + 1) α B₁ z (glueP (r + 1) (r' + 1) α B₁ z z')) ∧
        PairOn B₂ i j (glueP (r + 1) (r' + 1) α B₁ z z') z' ∧
          AgreeOffP (r + 1) (r' + 1) α B₂ (glueP (r + 1) (r' + 1) α B₁ z z') z') ↔
      PairOn (B₁ ∪ B₂) i j z z' ∧ AgreeOffP (r + 1) (r' + 1) α (B₁ ∪ B₂) z z' := by
  have hg : AgreeOffP (r + 1) (r' + 1) α B₁ z (glueP (r + 1) (r' + 1) α B₁ z z') := agreeOffP_glueP B₁ z z'
  have hg' : AgreeOnP (r + 1) (r' + 1) α B₁ (glueP (r + 1) (r' + 1) α B₁ z z') z' := agreeOnP_glueP B₁ z z'
  have hg2 : AgreeOnP (r + 1) (r' + 1) α B₂ z (glueP (r + 1) (r' + 1) α B₁ z z') :=
    hg.agreeOnP_of_disjoint hd
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨(pairOn_union B₁ B₂ i j z z').2 ⟨h1.of_agreeOnP (AgreeOnP.refl B₁ z) hg',
      h2.of_agreeOnP hg2.symm (AgreeOnP.refl B₂ z')⟩, (agreeOffP_glueP_iff B₁ B₂ z z').1 h3⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h1a, h1b⟩ := (pairOn_union B₁ B₂ i j z z').1 h1
    exact ⟨⟨h1a.of_agreeOnP (AgreeOnP.refl B₁ z) hg'.symm, hg⟩, h1b.of_agreeOnP hg2 (AgreeOnP.refl B₂ z'),
      (agreeOffP_glueP_iff B₁ B₂ z z').2 h2⟩

end PairOn

section LatPair

variable {r r' : ℕ} {α : Type} [DecidableEq α]

/-- The entries of `pairOp ⊗ 1` on the copies of the region `B`. -/
theorem locOp_pairOp_apply (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (z z' : PReg n q (r + 1) (r' + 1) × α) :
    locOp (r + 1) (r' + 1) α B (pairOp (q ^ B.card) i j) z z' =
      if PairOn B i j z z' ∧ AgreeOffP (r + 1) (r' + 1) α B z z' then 1 else 0 := by
  obtain ⟨x, s⟩ := z
  obtain ⟨x', s'⟩ := z'
  exact (pairOpSub_apply B (regionFinEquiv B) i j x x' s s').trans
    (if_congr (and_congr Iff.rfl and_assoc) rfl rfl)

/-- The pair projector of the region `B` is a `locOp`: `Ω^{ij}_B = h⁻¹ · pairOp h i j` on `B`, `h = q^{|B|}`. -/
theorem latPair_eq_locOp (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α B i j =
      ((q ^ B.card : ℕ) : ℂ)⁻¹ • locOp (r + 1) (r' + 1) α B (pairOp (q ^ B.card) i j) := by
  have hh : 0 < q ^ B.card := pow_pos (by omega) _
  have h0 : ((q ^ B.card : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have hc : locOp (r + 1) (r' + 1) α B (pairOp (q ^ B.card) i j) =
      ((q ^ B.card : ℕ) : ℂ) • latPair (q := q) α B i j :=
    bridgePairCompat_regionEquiv B hh (regionFinEquiv B) i j
  rw [hc, smul_smul, inv_mul_cancel₀ h0, one_smul]

theorem actsOn_latPair (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ActsOn (r + 1) (r' + 1) α B (latPair (q := q) α B i j) := by
  rw [latPair_eq_locOp hq]
  exact (actsOn_locOp (r + 1) (r' + 1) α B _).smul _

/-- The entries of `Ω^{ij}_B`, with the conditions on `B` and off `B` separated. -/
theorem latPair_apply_pairOn (hq : 1 ≤ q) (B : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    (z z' : PReg n q (r + 1) (r' + 1) × α) :
    latPair (q := q) α B i j z z' =
      if PairOn B i j z z' ∧ AgreeOffP (r + 1) (r' + 1) α B z z' then ((q ^ B.card : ℕ) : ℂ)⁻¹ else 0 := by
  rw [latPair_eq_locOp hq, Matrix.smul_apply, locOp_pairOp_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

variable [Fintype α]

/-- **Product of the pair projectors of disjoint regions**: `Ω^{ij}_{B₁} Ω^{ij}_{B₂} = Ω^{ij}_{B₁ ∪ B₂}`. -/
theorem latPair_mul_of_disjoint (hq : 1 ≤ q) {B₁ B₂ : Finset (Fin n)} (hd : Disjoint B₁ B₂) (i : Fin (r + 1))
    (j : Fin (r' + 1)) : latPair (q := q) α B₁ i j * latPair α B₂ i j = latPair α (B₁ ∪ B₂) i j := by
  have hX := actsOn_latPair (α := α) hq B₁ i j
  have hY := (actsOn_latPair (α := α) hq B₂ i j).fixesOn_of_disjoint hd.symm
  have hcard : ((q ^ B₁.card : ℕ) : ℂ)⁻¹ * ((q ^ B₂.card : ℕ) : ℂ)⁻¹ = ((q ^ (B₁ ∪ B₂).card : ℕ) : ℂ)⁻¹ := by
    rw [Finset.card_union_of_disjoint hd, pow_add, Nat.cast_mul, mul_inv]
  ext z z'
  rw [mul_apply_of_supp hX.supp hY.supp z z', latPair_apply_pairOn hq B₁, latPair_apply_pairOn hq B₂,
    latPair_apply_pairOn hq (B₁ ∪ B₂), ite_zero_mul_ite_zero, hcard]
  exact if_congr (pairOn_glueP_iff hd i j z z') rfl rfl

end LatPair

section Empty

variable {n q : ℕ} {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- The pair projector of the empty region is the identity. -/
theorem latPair_empty (hq : 1 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    latPair (q := q) α (∅ : Finset (Fin n)) i j = 1 := by
  ext z z'
  have h : (PairOn (∅ : Finset (Fin n)) i j z z' ∧ AgreeOffP (r + 1) (r' + 1) α (∅ : Finset (Fin n)) z z') ↔
      z = z' := by
    constructor
    · intro h
      exact Prod.ext (Prod.ext (funext fun m => funext fun t => h.2.1 m t (Finset.notMem_empty t))
        (funext fun l => funext fun t => h.2.2.1 l t (Finset.notMem_empty t))) h.2.2.2
    · rintro rfl
      exact ⟨⟨fun t ht => absurd ht (Finset.notMem_empty t), fun t ht => absurd ht (Finset.notMem_empty t),
        fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, AgreeOffP.refl _ _⟩
  rw [latPair_apply_pairOn hq, Matrix.one_apply, Finset.card_empty, pow_zero, Nat.cast_one, _root_.inv_one]
  exact if_congr h rfl rfl

end Empty

end StrongKDesign

end
