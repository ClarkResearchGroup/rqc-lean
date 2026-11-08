import BrickworkGap.Coderanged.Statement

/-!
# Theorem 34 of arXiv 2411.13739: the abstract linear-algebra core

Let `b : ι → E` be a finite family in a complex inner product space and `M` a matrix with
`G * M * G = G`, where `G = gram b` (a generalized inverse of the Gram matrix; this is the first
Penrose equation, and is all that is used). Put `c_τ = ∑_ρ M ρ τ • b ρ` (the co-basis),
`E v = ∑_τ v τ • c_τ` and `X = G * M`, so that `X σ τ = ⟪b σ, c_τ⟫`.

Main results (paper: Lemma 59, claims 1–3, L1611–1621, and Theorem 34, L693–704, proof L1600–1670):

* `X_mul_X`, `emb_X`, `emb_eq_zero_iff`: `X` is idempotent, `E (X v) = E v`, and `E v = 0 ↔ X v = 0`.
* `emb_gram`, `range_emb`: `E (G a) = ∑ a_ρ b_ρ`, so `E` maps onto `span b`.
* `map_emb_intersection`: `E` maps `{v : v|_S = 0} ∩ im X` onto `span b ∩ (span (b '' S))ᗮ`.
* `main`: `E` restricts to a linear isomorphism between these two spaces.
* `perp_le_span_cob`, `perp_eq_span_cob_of_X_eq_one`: the co-deranged span contains that complement,
  with equality when `X = 1` (`Corollary 33`).

The surjectivity of `E` onto `span b` (`emb_gram`) is used implicitly in the paper's surjectivity step.
-/

open Matrix

noncomputable section

namespace BrickworkGap.Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}

section Helpers

variable {b : ι → E}

/-- A vector is orthogonal to `span (b '' S)` iff it is orthogonal to each `b s`, `s ∈ S`. -/
theorem mem_orthogonal_span_image_iff (S : Set ι) (w : E) :
    w ∈ (Submodule.span ℂ (b '' S))ᗮ ↔ ∀ s ∈ S, inner ℂ (b s) w = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h s hs
    exact h _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      exact h s hs
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- A vector of `span b` orthogonal to every `b σ` is zero. -/
theorem eq_zero_of_mem_span_of_inner_eq_zero {w : E} (hw : w ∈ Submodule.span ℂ (Set.range b))
    (h : ∀ σ, inner ℂ (b σ) w = 0) : w = 0 := by
  have hperp : w ∈ (Submodule.span ℂ (b '' (Set.univ : Set ι)))ᗮ :=
    (mem_orthogonal_span_image_iff _ _).2 fun s _ => h s
  rw [Set.image_univ] at hperp
  exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hw hperp)

/-- Two vectors of `span b` with the same inner products against all `b σ` are equal. -/
theorem eq_of_mem_span_of_inner_eq {w w' : E} (hw : w ∈ Submodule.span ℂ (Set.range b))
    (hw' : w' ∈ Submodule.span ℂ (Set.range b)) (h : ∀ σ, inner ℂ (b σ) w = inner ℂ (b σ) w') :
    w = w' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_span_of_inner_eq_zero (Submodule.sub_mem _ hw hw') fun σ => ?_
  rw [inner_sub_right, h σ, sub_self]

end Helpers

section Core

variable [Fintype ι] (b : ι → E) (M : Matrix ι ι ℂ)

/-- Co-basis vector `c_τ = ∑_ρ M ρ τ • b ρ`. -/
def cob (τ : ι) : E := ∑ ρ, M ρ τ • b ρ

/-- The embedding `E v = ∑_τ v τ • c_τ`. -/
def emb : (ι → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ (cob b M)

/-- `X = G * M`, so `X σ τ = ⟪b σ, c_τ⟫`. -/
def X : Matrix ι ι ℂ := Matrix.gram ℂ b * M

theorem emb_apply (v : ι → ℂ) : emb b M v = ∑ τ, v τ • cob b M τ := by
  simp [emb, Fintype.linearCombination_apply]

theorem inner_cob (σ τ : ι) : inner ℂ (b σ) (cob b M τ) = X b M σ τ := by
  simp [cob, X, Matrix.mul_apply, mul_comm]

/-- `⟪b σ, E v⟫ = (X v)_σ`. -/
theorem inner_emb (σ : ι) (v : ι → ℂ) : inner ℂ (b σ) (emb b M v) = (X b M *ᵥ v) σ := by
  simp [emb_apply, inner_cob, Matrix.mulVec, dotProduct, mul_comm]

theorem cob_mem_span (τ : ι) : cob b M τ ∈ Submodule.span ℂ (Set.range b) :=
  Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, rfl⟩)

/-- `E v` lies in `span b`. -/
theorem emb_mem_span (v : ι → ℂ) : emb b M v ∈ Submodule.span ℂ (Set.range b) := by
  rw [emb_apply]
  exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (cob_mem_span b M τ)

section Gen

variable (hM : Matrix.gram ℂ b * M * Matrix.gram ℂ b = Matrix.gram ℂ b)
include hM

/-- `X` is idempotent (paper, Lemma 59.1; only `G M G = G` is needed). -/
theorem X_mul_X : X b M * X b M = X b M := by
  unfold X
  rw [← Matrix.mul_assoc, hM]

theorem X_mulVec_X_mulVec (v : ι → ℂ) : X b M *ᵥ (X b M *ᵥ v) = X b M *ᵥ v := by
  rw [Matrix.mulVec_mulVec, X_mul_X b M hM]

/-- `E (X v) = E v` (paper, Lemma 59.2). -/
theorem emb_X (v : ι → ℂ) : emb b M (X b M *ᵥ v) = emb b M v := by
  refine eq_of_mem_span_of_inner_eq (emb_mem_span b M _) (emb_mem_span b M _) fun σ => ?_
  rw [inner_emb, inner_emb, X_mulVec_X_mulVec b M hM]

/-- `E v = 0 ↔ X v = 0` (paper, Lemma 59.3). -/
theorem emb_eq_zero_iff (v : ι → ℂ) : emb b M v = 0 ↔ X b M *ᵥ v = 0 := by
  constructor
  · intro h
    funext σ
    rw [← inner_emb, h, inner_zero_right]
    rfl
  · intro h
    rw [← emb_X b M hM, h, map_zero]

/-- `E (G a) = ∑ a_ρ b_ρ`: the step the paper skips when showing that `E` is onto `span b`. -/
theorem emb_gram (a : ι → ℂ) :
    emb b M (Matrix.gram ℂ b *ᵥ a) = Fintype.linearCombination ℂ b a := by
  refine eq_of_mem_span_of_inner_eq (emb_mem_span b M _) ?_ fun σ => ?_
  · rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun ρ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ρ, rfl⟩)
  · rw [inner_emb, X, Matrix.mulVec_mulVec, hM, Fintype.linearCombination_apply, inner_sum]
    simp [inner_smul_right, Matrix.mulVec, dotProduct, mul_comm]

end Gen

section GenDec

variable [DecidableEq ι] (hM : Matrix.gram ℂ b * M * Matrix.gram ℂ b = Matrix.gram ℂ b)
include hM

/-- The image of `E` is `span b`. -/
theorem range_emb : LinearMap.range (emb b M) = Submodule.span ℂ (Set.range b) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact emb_mem_span b M v
  · rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    refine ⟨Matrix.gram ℂ b *ᵥ Pi.single σ 1, ?_⟩
    rw [emb_gram b M hM, Fintype.linearCombination_apply_single, one_smul]

/-- `E` is injective on `im X`. -/
theorem emb_injOn_range_X {v : ι → ℂ} (hv : v ∈ LinearMap.range (Matrix.toLin' (X b M)))
    (h : emb b M v = 0) : v = 0 := by
  obtain ⟨u, rfl⟩ := hv
  have hXu : Matrix.toLin' (X b M) u = X b M *ᵥ u := Matrix.toLin'_apply _ _
  rw [hXu] at h ⊢
  have h1 := (emb_eq_zero_iff b M hM _).1 h
  rwa [X_mulVec_X_mulVec b M hM] at h1

/-- The image of the intersection space under `E` (paper, Theorem 34, the two inclusions). -/
theorem map_emb_intersection (S : Set ι) :
    Submodule.map (emb b M) (vanishingOn S ⊓ LinearMap.range (Matrix.toLin' (X b M))) =
      Submodule.span ℂ (Set.range b) ⊓ (Submodule.span ℂ (b '' S))ᗮ := by
  ext w
  constructor
  · rintro ⟨v, ⟨hvS, u, rfl⟩, rfl⟩
    have hXu : Matrix.toLin' (X b M) u = X b M *ᵥ u := Matrix.toLin'_apply _ _
    rw [hXu] at hvS ⊢
    refine ⟨emb_mem_span b M _, (mem_orthogonal_span_image_iff S _).2 fun s hs => ?_⟩
    rw [inner_emb, X_mulVec_X_mulVec b M hM]
    exact hvS s hs
  · rintro ⟨hw, hwS⟩
    obtain ⟨u, rfl⟩ : w ∈ LinearMap.range (emb b M) := by rw [range_emb b M hM]; exact hw
    refine ⟨X b M *ᵥ u, ⟨?_, u, Matrix.toLin'_apply _ _⟩, emb_X b M hM u⟩
    intro s hs
    rw [← inner_emb]
    exact (mem_orthogonal_span_image_iff S _).1 hwS s hs

/-- **Abstract Theorem 34.** `E` restricts to a linear isomorphism from
`{v : v|_S = 0} ∩ im X` onto `span b ∩ (span (b '' S))ᗮ`. -/
theorem main (S : Set ι) :
    ∃ e : (vanishingOn S ⊓ LinearMap.range (Matrix.toLin' (X b M)) : Submodule ℂ (ι → ℂ)) ≃ₗ[ℂ]
      (Submodule.span ℂ (Set.range b) ⊓ (Submodule.span ℂ (b '' S))ᗮ : Submodule ℂ E),
      ∀ v, (e v : E) = emb b M v := by
  set I : Submodule ℂ (ι → ℂ) := vanishingOn S ⊓ LinearMap.range (Matrix.toLin' (X b M)) with hI
  set f : I →ₗ[ℂ] E := (emb b M).comp I.subtype with hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (emb_injOn_range_X b M hM v.2.2 hv)
  have hrange :
      LinearMap.range f = Submodule.span ℂ (Set.range b) ⊓ (Submodule.span ℂ (b '' S))ᗮ := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype]
    exact map_emb_intersection b M hM S
  exact ⟨(LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hrange), fun v => rfl⟩

/-- The complement of `span (b '' S)` inside `span b` lies in the span of the co-basis vectors with
labels outside `S`. -/
theorem perp_le_span_cob (S : Set ι) :
    Submodule.span ℂ (Set.range b) ⊓ (Submodule.span ℂ (b '' S))ᗮ ≤
      Submodule.span ℂ (cob b M '' Sᶜ) := by
  intro w hw
  rw [← map_emb_intersection b M hM S] at hw
  obtain ⟨v, ⟨hvS, _⟩, rfl⟩ := hw
  rw [emb_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  by_cases hτ : τ ∈ S
  · rw [hvS τ hτ, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, hτ, rfl⟩)

end GenDec

/-- If `X = 1` (e.g. `G` invertible and `M = G⁻¹`), the complement of `span (b '' S)` inside `span b`
is exactly the span of the co-basis vectors with labels outside `S`. -/
theorem perp_eq_span_cob_of_X_eq_one [DecidableEq ι] (hX : X b M = 1) (S : Set ι) :
    Submodule.span ℂ (Set.range b) ⊓ (Submodule.span ℂ (b '' S))ᗮ =
      Submodule.span ℂ (cob b M '' Sᶜ) := by
  have hM : Matrix.gram ℂ b * M * Matrix.gram ℂ b = Matrix.gram ℂ b := by
    have : X b M * Matrix.gram ℂ b = Matrix.gram ℂ b := by rw [hX, Matrix.one_mul]
    simpa [X] using this
  refine le_antisymm (perp_le_span_cob b M hM S) ?_
  rw [Submodule.span_le]
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨cob_mem_span b M τ, (mem_orthogonal_span_image_iff S _).2 fun s hs => ?_⟩
  rw [inner_cob, hX, Matrix.one_apply_ne]
  rintro rfl
  exact hτ hs

end Core

end BrickworkGap.Abstract
