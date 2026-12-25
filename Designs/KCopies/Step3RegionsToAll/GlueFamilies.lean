import Designs.KCopies.Averages.TotalVariation
import Designs.KCopies.Averages.Independent
import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step3RegionsToAll.TwoRegions

/-!
# Glue families of region maps

A family `F` of region maps is a glue family (`GlueFamily ℓ c F`) if every `F S` is completely positive, `F S` and
`F T` commute for disjoint `S`, `T`, and `F S ∘ F T ≤_CP c · F (S ∪ T)` whenever `S` and `T` share at least `ℓ` sites.
The region twirls of an ordinary sector (`p = 0` or `p' = 0`) form such a family. The relative-error results use this
in `Designs/Weak/Relative/HigherMoments/Merging/InitialCost.lean`. The chain that glues all blocks of a tile tree is in
`Misc/Designs/StrongKDesign/BlockMiddle/GlueChain.lean`.

## Main definitions

* `glueC q k ℓ = exp(4 k² / q^ℓ)`, the gluing constant of one overlap of size `≥ ℓ`.
* `ceComp F L`: the composition of the maps `F i` along the list `L`, head first.
* `GlueFamily ℓ c F`: the three properties above.

## Main results

* `ceComp_perm`: the composition along a permutation of pairwise commuting maps is the same;
* `regionCE_glue_cpLe'`: `E_S ∘ E_T ≤_CP exp(4 (p + p')² / q^{|S ∩ T|}) E_{S ∪ T}` in an ordinary sector;
* **`glueFamily_regionCE`**: the region twirls of an ordinary sector are a glue family with constant `glueC q k ℓ`;
* `isCP_ceComp`: a composition of completely positive maps is completely positive.

The twirls of disjoint regions commute by `regionCE_comm_of_disjoint` (`Designs/KCopies/Averages/DisjointGates.lean`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Composition of maps along a list -/

section List

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The composition of the maps `F i` along `L`, head first. -/
def ceComp {κ : Type*} (F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) :
    List κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
  | [] => LinearMap.id
  | i :: L => ceComp F L ∘ₗ F i

variable {κ : Type*} (F : κ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem ceComp_nil : ceComp F [] = LinearMap.id := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem ceComp_cons (i : κ) (L : List κ) : ceComp F (i :: L) = ceComp F L ∘ₗ F i := rfl

end List

namespace TileTree

variable (C : TileTree n)

end TileTree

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

/-! ## Glue families -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of region maps that is completely positive, commutes on disjoint regions and glues along overlaps of
size at least `ℓ` with constant `c`. -/
structure GlueFamily (ℓ : ℕ) (c : ℝ) (F : Finset (Fin n) → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) : Prop where
  cp : ∀ S, Rqc.IsCP (F S)
  comm : ∀ S T, Disjoint S T → F S ∘ₗ F T = F T ∘ₗ F S
  glue : ∀ S T, ℓ ≤ (S ∩ T).card → Rqc.CPLe (F S ∘ₗ F T) ((c : ℂ) • F (S ∪ T))

end Chain

/-! ## The region twirls of an ordinary sector -/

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

/-! ## Complete positivity of compositions -/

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
