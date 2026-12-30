import RqcLean.Matrix.Projections.Eigenspaces

/-!
# Norm bounds from intertwining maps

Let `A` act on a Hilbert space `H`, and `A'` on a second space `H'`. Suppose that enough linear maps `T : H → H'`
satisfy `T A = A' T`: for every nonzero vector `x` of a subspace `S`, which `A` preserves, one of them does not vanish
at `x`. Then the bounds of `A'` hold for `A` on `S`. The maps `T` need not be bounded in any way.

In the applications `S` consists of the operators of degree at most `d` on many copies, and `H'` of the operators on `d`
copies. So estimates for `d` copies hold for operators of degree `d` on any number of copies, without a dependence on
that number.

## Main results

* `Intertwines T A A'`; `Intertwines.add`, `.sub`, `.mul`, `.smul`, `.sum`, `.star_of_unitary`;
* **`re_inner_le_of_intertwines`**: bounds of quadratic forms, for self-adjoint `A`;
* **`norm_apply_le_of_intertwines`**: bounds of norms, if the same maps intertwine the adjoints.

**Proof idea.** A self-adjoint `A` has an eigenvector `x` in `S` for its largest eigenvalue on `S`. If `T x ≠ 0`, then
`T x` is an eigenvector of `A'` with the same eigenvalue.
-/

open scoped InnerProductSpace

noncomputable section

namespace Rqc

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- `T A = A' T`. -/
def Intertwines (T : H →ₗ[ℂ] H') (A : H →L[ℂ] H) (A' : H' →L[ℂ] H') : Prop := ∀ x, T (A x) = A' (T x)

section Algebra

variable {T : H →ₗ[ℂ] H'} {A B : H →L[ℂ] H} {A' B' : H' →L[ℂ] H'}

theorem Intertwines.one : Intertwines T (1 : H →L[ℂ] H) (1 : H' →L[ℂ] H') := fun _ => rfl

theorem Intertwines.add (h : Intertwines T A A') (g : Intertwines T B B') :
    Intertwines T (A + B) (A' + B') := fun x => by
  change T (A x + B x) = A' (T x) + B' (T x)
  rw [map_add, h x, g x]

theorem Intertwines.sub (h : Intertwines T A A') (g : Intertwines T B B') :
    Intertwines T (A - B) (A' - B') := fun x => by
  change T (A x - B x) = A' (T x) - B' (T x)
  rw [map_sub, h x, g x]

theorem Intertwines.smul (h : Intertwines T A A') (c : ℂ) : Intertwines T (c • A) (c • A') := fun x => by
  change T (c • A x) = c • A' (T x)
  rw [map_smul, h x]

theorem Intertwines.mul (h : Intertwines T A A') (g : Intertwines T B B') :
    Intertwines T (A * B) (A' * B') := fun x => by
  change T (A (B x)) = A' (B' (T x))
  rw [h, g]

theorem Intertwines.sum {κ : Type*} (s : Finset κ) {F : κ → H →L[ℂ] H} {F' : κ → H' →L[ℂ] H'}
    (h : ∀ i ∈ s, Intertwines T (F i) (F' i)) : Intertwines T (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := fun x => by
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi x

/-- A map that intertwines two unitary operators intertwines their inverses. -/
theorem Intertwines.star_of_unitary [CompleteSpace H] [CompleteSpace H'] (h : Intertwines T A A')
    (hA : A * star A = 1) (hA' : star A' * A' = 1) : Intertwines T (star A) (star A') := fun x => by
  have h1 : A (star A x) = x := DFunLike.congr_fun hA x
  have h2 : star A' (A' (T (star A x))) = T (star A x) := DFunLike.congr_fun hA' _
  rw [← h2, ← h, h1]

end Algebra

variable [FiniteDimensional ℂ H] [CompleteSpace H] {S : Submodule ℂ H}

/-- **Quadratic forms.** Let `A` be self-adjoint and preserve `S`. If the form of `A'` is at most `β ‖y‖²`, and for
every nonzero `x ∈ S` some map with `T x ≠ 0` intertwines `A` and `A'`, then the form of `A` is at most `β ‖x‖²` on
`S`. -/
theorem re_inner_le_of_intertwines {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {A' : H' →L[ℂ] H'} (hS : ∀ x ∈ S, A x ∈ S)
    {β : ℝ} (h : ∀ y, (⟪y, A' y⟫_ℂ).re ≤ β * ‖y‖ ^ 2)
    (hT : ∀ x ∈ S, x ≠ 0 → ∃ T : H →ₗ[ℂ] H', T x ≠ 0 ∧ Intertwines T A A') {x : H} (hx : x ∈ S) :
    (⟪x, A x⟫_ℂ).re ≤ β * ‖x‖ ^ 2 := by
  have hsym : (A : H →ₗ[ℂ] H).IsSymmetric := hA.isSymmetric
  have hS' : ∀ v ∈ S, (A : H →ₗ[ℂ] H) v ∈ S := hS
  have h1 := re_inner_le_of_eigenvalue_le (hsym.restrict_invariant hS') (C := β) ?_ ⟨x, hx⟩
  · exact h1
  · rintro lam ⟨u, hu⟩ hne he
    obtain ⟨T, hT0, hTA⟩ := hT u hu fun h0 => hne (Subtype.ext h0)
    have h2 : A u = (lam : ℂ) • u := congrArg Subtype.val he
    have h3 : A' (T u) = (lam : ℂ) • T u := by rw [← hTA, h2, map_smul]
    have h4 := h (T u)
    rw [h3, inner_smul_right, Complex.re_ofReal_mul,
      show (⟪T u, T u⟫_ℂ).re = ‖T u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (T u)] at h4
    exact le_of_mul_le_mul_right h4 (pow_pos (norm_pos_iff.2 hT0) 2)

/-- `⟪x, K* K x⟫ = ‖K x‖²`. -/
theorem re_inner_star_mul_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (x : E) : (⟪x, (star K * K) x⟫_ℂ).re = ‖K x‖ ^ 2 := by
  change (⟪x, star K (K x)⟫_ℂ).re = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (K x)

/-- **Norms.** Let `K` and its adjoint preserve `S`, and let `‖K'‖ ≤ β`. If for every nonzero `x ∈ S` some map with
`T x ≠ 0` intertwines `K` and `K'`, and also their adjoints, then `‖K x‖ ≤ β ‖x‖` on `S`. -/
theorem norm_apply_le_of_intertwines [CompleteSpace H'] {K : H →L[ℂ] H} {K' : H' →L[ℂ] H'} (hS : ∀ x ∈ S, K x ∈ S)
    (hS' : ∀ x ∈ S, star K x ∈ S) {β : ℝ} (h : ‖K'‖ ≤ β)
    (hT : ∀ x ∈ S, x ≠ 0 → ∃ T : H →ₗ[ℂ] H', T x ≠ 0 ∧ Intertwines T K K' ∧ Intertwines T (star K) (star K')) {x : H}
    (hx : x ∈ S) : ‖K x‖ ≤ β * ‖x‖ := by
  have hβ : 0 ≤ β := (norm_nonneg _).trans h
  have h1 := re_inner_le_of_intertwines (A := star K * K) (A' := star K' * K') (S := S) (β := β ^ 2)
    (IsSelfAdjoint.star_mul_self K) (fun y hy => hS' _ (hS y hy)) (fun y => ?_) (fun y hy hy0 => ?_) hx
  · rw [re_inner_star_mul_self, ← mul_pow] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (norm_nonneg _))).1 h1
  · rw [re_inner_star_mul_self, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((K'.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) 2
  · obtain ⟨T, hT0, h2, h3⟩ := hT y hy hy0
    exact ⟨T, hT0, h3.mul h2⟩

end Rqc

end
