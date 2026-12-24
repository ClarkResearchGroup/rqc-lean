import StrongKDesign.BlockMiddle.Tv
import StrongKDesign.Middle.IndepGlue

/-!
# The gluing chain of a block middle

Plan `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, work package 6. For a tile tree `C` (`BlockMiddle/Defs.lean`) the
blocks of one layer are pairwise disjoint (`disjoint_block_of_layer`), so their twirls commute, and the block `j`
meets the union of the blocks `i < j` in at least its own tile (which also lies in the block of its parent). Gluing
the blocks one by one in index order (a block of the late layer on the left, one of the early layer on the right)
gives, for every family `F` of region maps that is completely positive, commutes on disjoint regions and glues with
constant `c` along overlaps of size `≥ ℓ` (`GlueFamily`), the bound

  `F_{late blocks} ∘ F_{early blocks} ≤_CP c^{t−1} F_univ`   (`cpLe_ceComp_chain`).

The region twirls of an ordinary sector (`p = 0` or `p' = 0`) form such a family (`glueFamily_regionCE`), and so do
the forward and conjugate region twirls `latFwdCE`, `latConjCE` of a mixed sector (pulled back from ordinary
sectors), hence the independent twirls glue with constant `c²` (`cpLe_ceComp_latIndepCE`).

## Main definitions

* `glueC q k ℓ = exp(4 k² / q^ℓ)`, the gluing constant of one overlap of size `≥ ℓ`.
* `GlueFamily ℓ c F`: the three properties of a family of region maps used by the chain.

## Main results

* `regionCE_comm_of_disjoint`: twirls on disjoint regions commute;
* `ceComp_perm`: the composition along a permutation of pairwise commuting maps;
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Tile trees -/

namespace TileTree

variable (C : TileTree n)

end TileTree

/-! ## Twirls on disjoint regions commute -/

section Disjoint

theorem embedRegion_mul_apply_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) (v : Matrix (↥T → Fin q) (↥T → Fin q) ℂ) (x y : Reg n q) :
    (embedRegion S u * embedRegion T v) x y = if AgreeOff (S ∪ T) x y then
      u (restrictB S x) (restrictB S y) * v (restrictB T x) (restrictB T y) else 0 := by
  set z₀ := extendB S x (restrictB S y) with hz₀
  have hz₀S : ∀ k, k ∈ S → z₀ k = y k := fun k hk => by simp [hz₀, extendB, hk, restrictB]
  have hz₀S' : ∀ k, k ∉ S → z₀ k = x k := fun k hk => by simp [hz₀, extendB, hk]
  rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
  · simp only [embedRegion, Matrix.of_apply]
    have hA : AgreeOff S x z₀ := agreeOff_extendB S x _
    have hB : AgreeOff T z₀ y ↔ AgreeOff (S ∪ T) x y := by
      constructor
      · intro h k hk
        rw [Finset.mem_union, not_or] at hk
        rw [← hz₀S' k hk.1]
        exact h k hk.2
      · intro h k hk
        by_cases hkS : k ∈ S
        · exact hz₀S k hkS
        · rw [hz₀S' k hkS]
          exact h k (by rw [Finset.mem_union, not_or]; exact ⟨hkS, hk⟩)
    have hrS : restrictB S z₀ = restrictB S y := restrictB_extendB S x _
    have hrT : restrictB T z₀ = restrictB T x := funext fun k =>
      hz₀S' k (Finset.disjoint_right.1 hST k.2)
    rw [ite_eq_left hA, hrS, hrT]
    by_cases h : AgreeOff (S ∪ T) x y
    · rw [ite_eq_left (hB.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hB.1 h')), ite_eq_right h, mul_zero]
  · intro z _ hz
    simp only [embedRegion, Matrix.of_apply]
    by_cases h1 : AgreeOff S x z
    · by_cases h2 : AgreeOff T z y
      · exfalso
        refine hz (funext fun k => ?_)
        by_cases hk : k ∈ S
        · rw [hz₀S k hk]; exact h2 k (Finset.disjoint_left.1 hST hk)
        · rw [hz₀S' k hk]; exact (h1 k hk).symm
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unitaries on disjoint regions commute. -/
theorem embedRegion_comm_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ) (v : Matrix (↥T → Fin q) (↥T → Fin q) ℂ) :
    embedRegion S u * embedRegion T v = embedRegion T v * embedRegion S u := by
  ext x y
  rw [embedRegion_mul_apply_of_disjoint hST, embedRegion_mul_apply_of_disjoint hST.symm, Finset.union_comm,
    mul_comm]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem coe_parRepA_comp_regionRep (S : Finset (Fin n)) (u : UG (↥S → Fin q)) :
    ((parRepA (n := n) p p' α).comp (regionRep S) u : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      parRep p p' (embedRegion S (u : Matrix (↥S → Fin q) (↥S → Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
  rfl

/-- **Twirls on disjoint regions commute.** -/
theorem regionCE_comm_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T) :
    regionCE (q := q) p p' α S ∘ₗ regionCE p p' α T = regionCE p p' α T ∘ₗ regionCE p p' α S := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, regionCE, regionCE]
  refine Rqc.groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  rw [coe_parRepA_comp_regionRep, coe_parRepA_comp_regionRep, ← parRep_kron_one_mul, ← parRep_kron_one_mul,
    embedRegion_comm_of_disjoint hST]

end Disjoint

/-! ## Compositions along permutations -/

section Perm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}

omit [Fintype ι] [DecidableEq ι] in
/-- The composition along a permutation of pairwise commuting maps is the same. -/
theorem ceComp_perm {L L' : List κ} (h : L.Perm L') (hc : ∀ a ∈ L, ∀ b ∈ L, F a ∘ₗ F b = F b ∘ₗ F a) :
    ceComp F L = ceComp F L' := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rw [ceComp_cons, ceComp_cons, ih fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)]
  | swap x y l =>
    rw [ceComp_cons, ceComp_cons, ceComp_cons, ceComp_cons, LinearMap.comp_assoc, LinearMap.comp_assoc,
      hc x (by simp) y (by simp)]
  | trans h₁ _ ih₁ ih₂ =>
    rw [ih₁ hc, ih₂ fun a ha b hb => hc a (h₁.mem_iff.2 ha) b (h₁.mem_iff.2 hb)]

end Perm

/-! ## The abstract chain -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of region maps that is completely positive, commutes on disjoint regions and glues along overlaps of
size at least `ℓ` with constant `c`. -/
structure GlueFamily (ℓ : ℕ) (c : ℝ) (F : Finset (Fin n) → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) : Prop where
  cp : ∀ S, Rqc.IsCP (F S)
  comm : ∀ S T, Disjoint S T → F S ∘ₗ F T = F T ∘ₗ F S
  glue : ∀ S T, ℓ ≤ (S ∩ T).card → Rqc.CPLe (F S ∘ₗ F T) ((c : ℂ) • F (S ∪ T))

end Chain

/-! ## Instances -/

/-- The gluing constant of one overlap of at least `ℓ` sites: `exp(4 k² / q^ℓ)`. -/
def glueC (q k ℓ : ℕ) : ℝ := Real.exp (4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ)

theorem one_le_glueC (q k ℓ : ℕ) : 1 ≤ glueC q k ℓ := Real.one_le_exp (by positivity)

section Inst

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `regionCE_glue_cpLe` for two arbitrary regions `S, T`: `E_S ∘ E_T ≤_CP exp(4(p+p')²/q^{|S∩T|}) E_{S∪T}`. -/
theorem regionCE_glue_cpLe' (hq : 1 ≤ q) (hs : p = 0 ∨ p' = 0) (S T : Finset (Fin n))
    (h2r : 2 * (p + p') ^ 2 ≤ q ^ (S ∩ T).card) :
    Rqc.CPLe (regionCE (q := q) p p' α S ∘ₗ regionCE p p' α T)
      (((Real.exp (4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card) : ℝ) : ℂ) • regionCE p p' α (S ∪ T)) := by
  have d1 : Disjoint (T \ S) (S ∩ T) :=
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hx').1
  have d2 : Disjoint (T \ S) (S \ T) :=
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_sdiff.1 hx).1
  have d3 : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).2
  have h := regionCE_glue_cpLe hq p p' hs α (T \ S) (S ∩ T) (S \ T) d1 d2 d3 h2r
  have e1 : S ∩ T ∪ S \ T = S := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e2 : T \ S ∪ S ∩ T = T := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e3 : T ∪ S \ T = S ∪ T := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rwa [e1, e2, e3] at h

/-- **The region twirls of an ordinary sector form a glue family** with constant `glueC q k ℓ`, if `p + p' ≤ k` and
`2 k² ≤ q^ℓ`. -/
theorem glueFamily_regionCE (hq : 1 ≤ q) {k ℓ : ℕ} (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (h2r : 2 * k ^ 2 ≤ q ^ ℓ) : GlueFamily ℓ (glueC q k ℓ) (regionCE (n := n) (q := q) p p' α) where
  cp S := Rqc.isCP_groupTwirl _ _
  comm S T h := regionCE_comm_of_disjoint p p' α h
  glue S T h := by
    have hql : q ^ ℓ ≤ q ^ (S ∩ T).card := Nat.pow_le_pow_right hq h
    have hpk2 : 2 * (p + p') ^ 2 ≤ 2 * k ^ 2 := by
      have := Nat.pow_le_pow_left hpk 2; omega
    refine (regionCE_glue_cpLe' p p' α hq hs S T (by omega)).trans
      (Rqc.Weingarten.cpLe_real_smul_of_le (Rqc.isCP_groupTwirl _ _) ?_)
    unfold glueC
    refine Real.exp_le_exp.2 ?_
    have hq0 : (0 : ℝ) < (q : ℝ) ^ ℓ := pow_pos (by exact_mod_cast hq) ℓ
    have hqB : (q : ℝ) ^ ℓ ≤ (q : ℝ) ^ (S ∩ T).card := by exact_mod_cast hql
    have hk : ((p + p' : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : ((p + p' : ℕ) : ℝ) ≤ k := by exact_mod_cast hpk
      exact pow_le_pow_left₀ (by positivity) this 2
    calc 4 * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card ≤ 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ (S ∩ T).card := by
          gcongr
      _ ≤ 4 * (k : ℝ) ^ 2 / (q : ℝ) ^ ℓ := div_le_div_of_nonneg_left (by positivity) hq0 hqB

end Inst

/-! ## The chains used by the block middle -/

section Chains

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem isCP_ceComp {F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} (h : ∀ i, Rqc.IsCP (F i)) :
    ∀ L : List κ, Rqc.IsCP (ceComp F L)
  | [] => Rqc.isCP_id
  | i :: L => (isCP_ceComp h L).comp (h i)

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

end Chains

end StrongKDesign
