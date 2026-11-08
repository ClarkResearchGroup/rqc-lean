import Mathlib

/-!
# Characteristic polynomials of restrictions, quotients and products

Generic linear algebra used for Theorem 1.5 of `BrauerLevels/note/main.tex` (L81–130). Nothing here
mentions towers; these lemmas may later move to the core `RqcLean`.

## Main results

* `charpoly_eq_mul_of_isCompl`: if `V = p ⊕ q` with `p`, `q` both `f`-invariant, then
  `χ_f = χ_{f|p} χ_{f|q}`.
* `charpoly_eq_restrict_mul_of_surjective`: if `φ : V ↠ V'` intertwines `A` and `A'`, then
  `χ_A = χ_{A|ker φ} χ_{A'}`; hence `charpoly_dvd_of_surjective`: `χ_{A'} ∣ χ_A` (note L117).
* `charpoly_pi_const`: `χ(⊕_{i ∈ ι} A) = χ_A ^ |ι|`.
* `charpoly_restrict_eq_mul_orthogonal`: for invariant `p ≤ r` (inner product space),
  `χ_{f|r} = χ_{f|p} χ_{f|r ⊓ pᗮ}`.
* `charpoly_restrict_congr`, `charpoly_restrict_top`, `charpoly_restrict_bot`,
  `charpoly_restrict_restrict`: bookkeeping.
-/

open LinearMap Polynomial Module

noncomputable section

namespace BrauerLevels

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- Complementary invariant subspaces split the characteristic polynomial. -/
theorem charpoly_eq_mul_of_isCompl (f : Module.End K V) {p q : Submodule K V} (h : IsCompl p q)
    (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) :
    f.charpoly = (f.restrict hp).charpoly * (f.restrict hq).charpoly := by
  let e := Submodule.prodEquivOfIsCompl p q h
  have hψ : (f.restrict hp).prodMap (f.restrict hq) = e.symm.conj f := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply e.injective
    simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply, prodMap_apply]
    simp [e, Submodule.coe_prodEquivOfIsCompl', LinearMap.restrict_apply]
  rw [← e.symm.charpoly_conj f, ← hψ, charpoly_prodMap]

/-- The charpoly of a restriction only depends on the subspace. -/
theorem charpoly_restrict_congr (f : Module.End K V) {p q : Submodule K V} (hpq : p = q)
    (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) :
    (f.restrict hp).charpoly = (f.restrict hq).charpoly := by
  subst hpq; rfl

theorem charpoly_restrict_top (f : Module.End K V) (h : ∀ x ∈ (⊤ : Submodule K V), f x ∈ ⊤) :
    (f.restrict h).charpoly = f.charpoly := by
  let e : (⊤ : Submodule K V) ≃ₗ[K] V := Submodule.topEquiv
  rw [← e.charpoly_conj (f.restrict h)]
  congr 1

omit [FiniteDimensional K V] in
theorem charpoly_restrict_bot (f : Module.End K V) (h : ∀ x ∈ (⊥ : Submodule K V), f x ∈ ⊥) :
    (f.restrict h).charpoly = 1 := by
  have : finrank K (⊥ : Submodule K V) = 0 := finrank_bot K V
  rw [← charpoly_natDegree (f.restrict h)] at this
  exact Polynomial.eq_one_of_monic_natDegree_zero (charpoly_monic _) this

/-- A surjective intertwiner splits off the charpoly of the target. -/
theorem charpoly_eq_restrict_mul_of_surjective (φ : V →ₗ[K] V') (hφ : Function.Surjective φ)
    (A : Module.End K V) (A' : Module.End K V') (hA : φ ∘ₗ A = A' ∘ₗ φ)
    (hW : ∀ x ∈ LinearMap.ker φ, A x ∈ LinearMap.ker φ) :
    A.charpoly = (A.restrict hW).charpoly * A'.charpoly := by
  classical
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl φ.ker
  have hφx : ∀ x, φ (A x) = A' (φ x) := fun x => congrArg (· x) hA
  -- `φ|_C : C ≃ V'`
  have hinj : Function.Injective (φ ∘ₗ C.subtype) := by
    intro x y hxy
    have hxW : (x : V) - y ∈ φ.ker := by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at hxy
      simp [LinearMap.mem_ker, map_sub, hxy]
    have : (x : V) - y ∈ φ.ker ⊓ C := ⟨hxW, C.sub_mem x.2 y.2⟩
    rw [hWC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at this
    exact Subtype.ext this
  have hsurj : Function.Surjective (φ ∘ₗ C.subtype) := by
    intro y
    obtain ⟨v, rfl⟩ := hφ y
    refine ⟨C.projectionOnto φ.ker hWC.symm v, ?_⟩
    have h1 := Submodule.projection_add_projection_eq_self hWC v
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    conv_rhs => rw [← h1]
    rw [map_add]
    have : φ ((φ.ker).projection C hWC v) = 0 := Submodule.projection_apply_mem hWC v
    rw [this, zero_add]
    rfl
  let eC : C ≃ₗ[K] V' := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
  let e := Submodule.prodEquivOfIsCompl φ.ker C hWC
  let bW := Module.finBasis K φ.ker
  let bC := Module.finBasis K C
  let b := (bW.prod bC).map e
  let b' := bC.map eC
  have key : ∀ x : V, φ (C.projectionOnto φ.ker hWC.symm x : V) = φ x := by
    intro x
    have h1 := Submodule.projection_add_projection_eq_self hWC x
    conv_rhs => rw [← h1]
    rw [map_add]
    have : φ ((φ.ker).projection C hWC x) = 0 := Submodule.projection_apply_mem hWC x
    rw [this, zero_add]
    rfl
  have hM : LinearMap.toMatrix b b A =
      Matrix.fromBlocks (LinearMap.toMatrix bW bW (A.restrict hW))
        (LinearMap.toMatrix b b A).toBlocks₁₂ 0 (LinearMap.toMatrix b' b' A') := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b A)]
    congr 1
    · ext i j
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.toMatrix_apply, b,
        Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl]
      congr 2
      rw [Submodule.prodEquivOfIsCompl_symm_apply]
      apply Subtype.ext
      simp [e, Basis.prod_apply, LinearMap.restrict_apply, Submodule.coe_prodEquivOfIsCompl']
      exact hW _ (bW j).2
    · ext i j
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, b,
        Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inr,
        Matrix.zero_apply]
      have : A (e ((bW.prod bC) (Sum.inl j))) ∈ φ.ker := by
        simp only [e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
        simp only [Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, ZeroMemClass.coe_zero,
          add_zero]
        exact hW _ (bW j).2
      rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ hWC).mpr this]
      simp
    · ext i j
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply, b, b',
        Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inr]
      congr 2
      rw [Submodule.prodEquivOfIsCompl_symm_apply]
      apply eC.injective
      rw [LinearEquiv.apply_symm_apply]
      show φ ((C.projectionOnto φ.ker hWC.symm _ : C) : V) = _
      rw [key]
      simp only [e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl', Sum.elim_inr,
        Function.comp_apply, LinearMap.coe_inr, ZeroMemClass.coe_zero, zero_add, hφx]
      rfl
  rw [← LinearMap.charpoly_toMatrix A b, hM, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

/-- **Note L117.** If `φ : V ↠ V'` intertwines `A` and `A'`, then `χ_{A'} ∣ χ_A`. -/
theorem charpoly_dvd_of_surjective (φ : V →ₗ[K] V') (hφ : Function.Surjective φ)
    (A : Module.End K V) (A' : Module.End K V') (hA : φ ∘ₗ A = A' ∘ₗ φ) :
    A'.charpoly ∣ A.charpoly := by
  have hW : ∀ x ∈ LinearMap.ker φ, A x ∈ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := congrArg (· x) hA
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    rw [this, hx, map_zero]
  rw [charpoly_eq_restrict_mul_of_surjective φ hφ A A' hA hW]
  exact dvd_mul_left _ _

/-- `χ(f|r)` for invariant `p ≤ r`: restricting the restriction to `p` gives `χ(f|p)`. -/
theorem charpoly_restrict_restrict (f : Module.End K V) {p r : Submodule K V} (hpr : p ≤ r)
    (hr : ∀ x ∈ r, f x ∈ r) (hp : ∀ x ∈ p, f x ∈ p)
    (hp' : ∀ x ∈ p.comap r.subtype, f.restrict hr x ∈ p.comap r.subtype) :
    ((f.restrict hr).restrict hp').charpoly = (f.restrict hp).charpoly := by
  let e := Submodule.comapSubtypeEquivOfLe hpr
  rw [← e.charpoly_conj]
  congr 1

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- For invariant `p ≤ r` with `r ⊓ pᗮ` invariant, `χ(f|r) = χ(f|p) χ(f|r ⊓ pᗮ)`. -/
theorem charpoly_restrict_eq_mul_orthogonal (f : Module.End ℂ E) {p r : Submodule ℂ E}
    (hpr : p ≤ r) (hr : ∀ x ∈ r, f x ∈ r) (hp : ∀ x ∈ p, f x ∈ p)
    (hq : ∀ x ∈ r ⊓ pᗮ, f x ∈ r ⊓ pᗮ) :
    (f.restrict hr).charpoly = (f.restrict hp).charpoly * (f.restrict hq).charpoly := by
  have hc : IsCompl (p.comap r.subtype) ((r ⊓ pᗮ).comap r.subtype) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      have : (x : E) ∈ p ⊓ pᗮ := ⟨hx, hx'.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
      exact Subtype.ext this
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      rw [Submodule.mem_sup]
      have h1 : p.starProjection x ∈ r := hpr (p.starProjection_apply_mem x)
      refine ⟨⟨_, h1⟩, p.starProjection_apply_mem x,
        ⟨(x : E) - p.starProjection x, r.sub_mem x.2 h1⟩,
        ⟨r.sub_mem x.2 h1, Submodule.sub_starProjection_mem_orthogonal (K := p) _⟩, ?_⟩
      apply Subtype.ext
      simp
  have hp' : ∀ x ∈ p.comap r.subtype, f.restrict hr x ∈ p.comap r.subtype :=
    fun x hx => hp _ hx
  have hq' : ∀ x ∈ (r ⊓ pᗮ).comap r.subtype, f.restrict hr x ∈ (r ⊓ pᗮ).comap r.subtype :=
    fun x hx => hq _ hx
  rw [charpoly_eq_mul_of_isCompl (f.restrict hr) hc hp' hq',
    charpoly_restrict_restrict f hpr hr hp hp', charpoly_restrict_restrict f inf_le_left hr hq hq']

end Inner

variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The blockwise map `⊕_{i ∈ ι} A` on `ι → M`. -/
def piMapConst (ι : Type*) (A : Module.End K M) : Module.End K (ι → M) :=
  LinearMap.pi fun i => A ∘ₗ LinearMap.proj i

omit [FiniteDimensional K M] in
@[simp] theorem piMapConst_apply (ι : Type*) (A : Module.End K M) (x : ι → M) (i : ι) :
    piMapConst ι A x i = A (x i) := rfl

theorem charpoly_piMapConst_fin (A : Module.End K M) :
    ∀ m : ℕ, (piMapConst (Fin m) A).charpoly = A.charpoly ^ m
  | 0 => by
    rw [pow_zero]
    have : finrank K (Fin 0 → M) = 0 := finrank_zero_of_subsingleton
    rw [← charpoly_natDegree (piMapConst (Fin 0) A)] at this
    exact Polynomial.eq_one_of_monic_natDegree_zero (charpoly_monic _) this
  | m + 1 => by
    let e : (M × (Fin m → M)) ≃ₗ[K] (Fin (m + 1) → M) :=
      Fin.consLinearEquiv K (fun _ : Fin (m + 1) => M)
    have h : e.symm.conj (piMapConst (Fin (m + 1)) A) = A.prodMap (piMapConst (Fin m) A) := by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply e.injective
      simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply]
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [e, piMapConst_apply]
    rw [← e.symm.charpoly_conj, h, charpoly_prodMap, charpoly_piMapConst_fin A m, pow_succ']

/-- `χ(⊕_{i ∈ ι} A) = χ_A ^ |ι|`. -/
theorem charpoly_pi_const (ι : Type*) [Fintype ι] (A : Module.End K M) :
    (piMapConst ι A).charpoly = A.charpoly ^ Fintype.card ι := by
  classical
  let σ := Fintype.equivFin ι
  let e : (ι → M) ≃ₗ[K] (Fin (Fintype.card ι) → M) := LinearEquiv.funCongrLeft K M σ.symm
  have h : e.conj (piMapConst ι A) = piMapConst (Fin (Fintype.card ι)) A := by
    apply LinearMap.ext
    intro x
    funext i
    simp [e, LinearEquiv.conj_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft,
      piMapConst_apply]
  rw [← e.charpoly_conj, h, charpoly_piMapConst_fin]

end BrauerLevels
