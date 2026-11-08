import BrickworkGap.Coderanged.Statement

/-!
# Derangement labels (Definition 27, Lemma 28) and the span-partition lemma

Proves, for arXiv 2411.13739:

* the combinatorial part of Lemma 28 (L611–621): a label tuple is non-deranged iff it is not a complete
  derangement (`mem_nonDeranged_iff`, `lemma28Labels`, `completeDerangement_eq_compl`), including the
  paper's normalization of the fixed point to `k = t` (`nonDeranged_eq_last`) and the two-site remark
  of L606 (`mem_completeDerangement_iff_two_site`);
* a general lemma: for a linearly independent family and any index set `S`, the spans of the images of
  `Sᶜ` and `S` are disjoint with sum the span of the whole family (`span_image_compl_isCompl`);
* Lemma 28 for linearly independent permutation states (`lemma28_of_linearIndependent`), to be applied
  with `PermStatesLinearIndependent` when `t ≤ q`.
-/

open Equiv

noncomputable section

namespace BrickworkGap

variable {N t : ℕ}

/-- A tuple of permutations is non-deranged iff there is a common value `σ₁(k) = ⋯ = σ_N(k)`. -/
theorem mem_nonDeranged_iff (σ : Fin N → Perm (Fin t)) :
    σ ∈ nonDeranged N t ↔ ∃ k : Fin t, ∀ i j, σ i k = σ j k := by
  constructor
  · rintro ⟨k, π, ρ, τ, hτ, hσ⟩
    refine ⟨ρ⁻¹ k, fun i j => ?_⟩
    simp [hσ, hτ]
  · rintro ⟨k, hk⟩
    obtain ⟨c, hc⟩ : ∃ c, ∀ i, σ i k = c := by
      rcases isEmpty_or_nonempty (Fin N) with h | ⟨⟨i₀⟩⟩
      · exact ⟨k, fun i => isEmptyElim i⟩
      · exact ⟨σ i₀ k, fun i => hk i i₀⟩
    refine ⟨k, Equiv.swap k c, 1, fun i => (Equiv.swap k c)⁻¹ * σ i, fun i => ?_, fun i => ?_⟩
    · simp [Perm.mul_apply, hc]
    · simp

/-- **Lemma 28, combinatorial part** (L611–621): the non-deranged labels are exactly the complement
of the complete derangements. -/
theorem lemma28Labels : Lemma28Labels := by
  intro N t
  ext σ
  rw [mem_nonDeranged_iff]
  simp [completeDerangement]

/-- The complete derangements are the complement of the non-deranged labels. -/
theorem completeDerangement_eq_compl (N t : ℕ) :
    completeDerangement N t = (nonDeranged N t)ᶜ := by
  rw [lemma28Labels N t, compl_compl]

/-- The non-deranged labels can be described with the stabilizer of any fixed point `k₀`
(conjugate by the transposition `(k k₀)`). -/
theorem nonDeranged_eq_fixed (N t : ℕ) (k₀ : Fin t) :
    nonDeranged N t = {σ | ∃ (π ρ : Perm (Fin t)) (τ : Fin N → Perm (Fin t)),
      (∀ i, τ i k₀ = k₀) ∧ ∀ i, σ i = π * τ i * ρ} := by
  ext σ
  constructor
  · rintro ⟨k, π, ρ, τ, hτ, hσ⟩
    set s : Perm (Fin t) := Equiv.swap k k₀ with hs
    have hss : s * s = 1 := Equiv.swap_mul_self k k₀
    refine ⟨π * s, s * ρ, fun i => s * τ i * s, fun i => ?_, fun i => ?_⟩
    · simp [hs, Perm.mul_apply, hτ]
    · rw [hσ i]
      calc π * τ i * ρ = π * (s * s) * τ i * (s * s) * ρ := by simp [hss]
        _ = π * s * (s * τ i * s) * (s * ρ) := by simp only [mul_assoc]
  · rintro ⟨π, ρ, τ, hτ, hσ⟩
    exact ⟨k₀, π, ρ, τ, hτ, hσ⟩

/-- The paper's form of the non-deranged labels `S_t² ∘ S_{t-1}^{×N}`, with `S_{t-1}` the stabilizer
of the last point `t`. -/
theorem nonDeranged_eq_last (N t' : ℕ) :
    nonDeranged N (t' + 1) = {σ | ∃ (π ρ : Perm (Fin (t' + 1))) (τ : Fin N → Perm (Fin (t' + 1))),
      (∀ i, τ i (Fin.last t') = Fin.last t') ∧ ∀ i, σ i = π * τ i * ρ} :=
  nonDeranged_eq_fixed N (t' + 1) (Fin.last t')

/-- Two-site remark (L606): `(σ, τ)` is a complete derangement iff `σ⁻¹ τ` is a derangement. -/
theorem mem_completeDerangement_iff_two_site (σ τ : Perm (Fin t)) :
    (![σ, τ] : Fin 2 → Perm (Fin t)) ∈ completeDerangement 2 t ↔ σ⁻¹ * τ ∈ derangements (Fin t) := by
  have h2 : ∀ k : Fin t, (∀ i j : Fin 2, (![σ, τ] : Fin 2 → Perm (Fin t)) i k =
      (![σ, τ] : Fin 2 → Perm (Fin t)) j k) ↔ σ k = τ k := by
    intro k
    constructor
    · intro h
      simpa using h 0 1
    · intro h i j
      fin_cases i <;> fin_cases j <;> simp [h]
  simp only [completeDerangement, derangements, Set.mem_ofPred_eq, not_exists, h2]
  refine forall_congr' fun k => ?_
  rw [Perm.mul_apply, Ne, Perm.inv_eq_iff_eq, eq_comm]

/-- For a linearly independent family and any index set `S`, the spans of the images of `Sᶜ` and `S`
are disjoint and together span the whole family. -/
theorem span_image_compl_isCompl {ι E : Type*} [AddCommGroup E] [Module ℂ E] {b : ι → E}
    (hb : LinearIndependent ℂ b) (S : Set ι) :
    Disjoint (Submodule.span ℂ (b '' Sᶜ)) (Submodule.span ℂ (b '' S)) ∧
      Submodule.span ℂ (b '' Sᶜ) ⊔ Submodule.span ℂ (b '' S) = Submodule.span ℂ (Set.range b) := by
  refine ⟨hb.disjoint_span_image disjoint_compl_left, ?_⟩
  rw [← Submodule.span_union, ← Set.image_union, Set.compl_union_self, Set.image_univ]

/-- **Lemma 28** for linearly independent permutation states (in particular when `t ≤ q`). -/
theorem lemma28_of_linearIndependent {N t : ℕ} (q : Fin N → ℕ)
    (h : LinearIndependent ℂ (permStateN q t)) :
    Disjoint (derangedSpan q t) (nonDerangedSpan q t) ∧
      derangedSpan q t ⊔ nonDerangedSpan q t = permSpan q t := by
  have key := span_image_compl_isCompl h (completeDerangement N t)
  have hnd : nonDeranged N t = (completeDerangement N t)ᶜ := lemma28Labels N t
  simp only [derangedSpan, nonDerangedSpan, permSpan, hnd]
  exact ⟨key.1.symm, by rw [sup_comm]; exact key.2⟩

end BrickworkGap
