import Mathlib.Analysis.InnerProductSpace.Adjoint
import RqcLean.Matrix.Projections.TwoLayers

/-!
# Projections onto the vectors fixed by a family of isometries

Let `V` be a complex inner product space.

## Main results

* `norm_comp_sub_le_of_range`: for symmetric projections `B`, `G` and a linear map `A` that fixes the
  range of `G`, with `G` below `B`, the bound
  `‖A B - G‖ ≤ c` follows from `‖A y‖ ≤ c ‖y‖` for the vectors `y` with `B y = y` and `G y = 0`;
* `norm_le_of_inner_le`: that bound follows in turn from `|⟨y, z⟩| ≤ c ‖y‖ ‖z‖` for all `z` in the range of `A`;
* `starProjection_map_comm`: a symmetric operator that maps a subspace to itself commutes with the projection onto it;
* `exists_mem_map_eq`: if a symmetric operator `A` maps the subspace `K` to itself and `v ∈ K` is orthogonal to the
  kernel of `A` in `K`, then `v = A u` with `u ∈ K`;
* `starProjection_map_isometry`: `K.starProjection (C x) = K.starProjection x` for an isometry `C` that fixes `K`;
* **`starProjection_sum_smul`**: let `K` be the space of vectors fixed by isometries `C r`, and let `C r` permute a
  finite family `e i` by `σ r`. Then the projection onto `K` maps `∑ i, f i • e i` to `∑ i, g i • e i`, where `g` is the
  projection of `f` onto the functions that are invariant under all `σ r`.
-/

noncomputable section

namespace Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## Two projections -/

/-- Let `A` and `B` fix the range of `G`. If `‖A y‖ ≤ c ‖y‖` for all `y` in the range of `B` with `G y = 0`, then
`‖A B - G‖ ≤ c`. -/
theorem norm_comp_sub_le_of_range {A B G : V →ₗ[ℂ] V} (hB : B.IsSymmetricProjection)
    (hG : G.IsSymmetricProjection) (hGfix : ∀ x, G x = x → A x = x ∧ B x = x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, B y = y → G y = 0 → ‖A y‖ ≤ c * ‖y‖) (x : V) : ‖A (B x) - G x‖ ≤ c * ‖x‖ := by
  obtain ⟨h1, h2⟩ := hGfix (G x) (symProj_idem hG x)
  have hGB := symProj_comp_eq_of_fixed hB hG (fun z hz => (hGfix z hz).2) x
  have e1 : A (B x) - G x = A (B (x - G x)) := by rw [map_sub, map_sub, h2, h1]
  have e2 : G (B (x - G x)) = 0 := by
    rw [symProj_comp_eq_of_fixed hB hG (fun z hz => (hGfix z hz).2), map_sub, symProj_idem hG, sub_self]
  have h3 : ‖B (x - G x)‖ ≤ ‖x - G x‖ := by
    have h := symProj_norm_sq_sub hB (x - G x)
    exact le_of_sq_le_sq (by nlinarith only [h, sq_nonneg ‖x - G x - B (x - G x)‖]) (norm_nonneg _)
  rw [e1]
  exact (h _ (symProj_idem hB _) e2).trans
    (mul_le_mul_of_nonneg_left (h3.trans (symProj_norm_sub_le hG x)) hc)

/-- If `|⟨y, z⟩| ≤ c ‖y‖ ‖z‖` for `z = A y`, then `‖A y‖ ≤ c ‖y‖`. -/
theorem norm_le_of_inner_le {A : V →ₗ[ℂ] V} (hA : A.IsSymmetricProjection) {c : ℝ} (hc : 0 ≤ c) {y : V}
    (h : ‖inner ℂ y (A y)‖ ≤ c * ‖y‖ * ‖A y‖) : ‖A y‖ ≤ c * ‖y‖ := by
  have h1 : ‖A y‖ ^ 2 ≤ c * ‖y‖ * ‖A y‖ := by
    rw [← symProj_re_inner hA]
    exact (Complex.re_le_norm _).trans h
  rcases (norm_nonneg (A y)).eq_or_lt with h2 | h2
  · rw [← h2]
    positivity
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h2

/-! ## Operators that preserve a subspace -/

/-- A symmetric operator that maps `K` to itself commutes with the projection onto `K`. -/
theorem starProjection_map_comm {K : Submodule ℂ V} [K.HasOrthogonalProjection] {A : V →ₗ[ℂ] V}
    (hA : A.IsSymmetric) (hK : ∀ x ∈ K, A x ∈ K) (x : V) : K.starProjection (A x) = A (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hK _ (K.starProjection_apply_mem x)) fun w hw => ?_
  rw [← map_sub, hA]
  exact K.starProjection_inner_eq_zero x _ (hK w hw)

/-- Let the symmetric operator `A` map `K` to itself. A vector of `K` that is orthogonal to `ker A ∩ K` is `A u` for
some `u ∈ K`. -/
theorem exists_mem_map_eq [FiniteDimensional ℂ V] {K : Submodule ℂ V} {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric)
    (hK : ∀ x ∈ K, A x ∈ K) {v : V} (hv : v ∈ K) (h : ∀ w ∈ K, A w = 0 → inner ℂ w v = 0) :
    ∃ u ∈ K, A u = v := by
  have hker : v ∈ (LinearMap.ker A)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have h1 : A (K.starProjection w) = 0 := by
      rw [← starProjection_map_comm hA hK, LinearMap.mem_ker.1 hw, map_zero]
    rw [← h _ (K.starProjection_apply_mem w) h1, ← sub_eq_zero, ← inner_sub_left]
    exact K.starProjection_inner_eq_zero w v hv
  rw [← hA.orthogonal_range, Submodule.orthogonal_orthogonal] at hker
  obtain ⟨u, rfl⟩ := hker
  refine ⟨K.starProjection u, K.starProjection_apply_mem u, ?_⟩
  rw [← starProjection_map_comm hA hK, Submodule.starProjection_eq_self_iff.2 hv]

/-! ## Isometries -/

/-- An isometry that fixes the vectors of `K` does not change the projection onto `K`. -/
theorem starProjection_map_isometry {K : Submodule ℂ V} [K.HasOrthogonalProjection] {C : V →ₗ[ℂ] V}
    (hC : ∀ x y, inner ℂ (C x) (C y) = inner ℂ x y) (hK : ∀ x ∈ K, C x = x) (x : V) :
    K.starProjection (C x) = K.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K.starProjection_apply_mem x) fun w hw => ?_
  have h1 : inner ℂ (C x) w = inner ℂ x w := by
    conv_lhs => rw [← hK w hw]
    exact hC x w
  rw [inner_sub_left, h1, ← inner_sub_left]
  exact K.starProjection_inner_eq_zero x w hw

/-- Let `K` be the space of the vectors fixed by the isometries `C r`, and let `C r` map `e i` to `e (σ r i)`. If `g` is
invariant under all `σ r` and `f` and `g` have the same pairing with every invariant function, then the projection onto
`K` maps `∑ i, f i • e i` to `∑ i, g i • e i`. -/
theorem starProjection_sum_smul {κ ι : Type*} [Fintype ι] {K : Submodule ℂ V} [K.HasOrthogonalProjection]
    {C : κ → V →ₗ[ℂ] V} (hC : ∀ r x y, inner ℂ (C r x) (C r y) = inner ℂ x y) (hK : ∀ x, x ∈ K ↔ ∀ r, C r x = x)
    {σ : κ → Equiv.Perm ι} {e : ι → V} (he : ∀ r i, C r (e i) = e (σ r i)) {f g : ι → ℝ}
    (hg : ∀ r i, g (σ r i) = g i)
    (hfg : ∀ ψ : ι → ℝ, (∀ r i, ψ (σ r i) = ψ i) → ∑ i, f i * ψ i = ∑ i, g i * ψ i) :
    K.starProjection (∑ i, (f i : ℂ) • e i) = ∑ i, (g i : ℂ) • e i := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hK _).2 fun r => ?_) fun w hw => ?_
  · rw [map_sum, ← Equiv.sum_comp (σ r) fun i => (g i : ℂ) • e i]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, he, hg]
  · have hψ : ∀ r i, inner ℂ (e (σ r i)) w = inner ℂ (e i) w := fun r i => by
      conv_lhs => rw [← (hK w).1 hw r, ← he, hC]
    have h : ∀ k : ι → ℝ, inner ℂ (∑ i, (k i : ℂ) • e i) w
        = ((∑ i, k i * (inner ℂ (e i) w).re : ℝ) : ℂ) + ((∑ i, k i * (inner ℂ (e i) w).im : ℝ) : ℂ) * Complex.I := by
      intro k
      rw [sum_inner, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, Complex.conj_ofReal]
      conv_lhs => rw [← Complex.re_add_im (inner ℂ (e i) w)]
      push_cast
      ring
    rw [inner_sub_left, h, h, hfg _ fun r i => by rw [hψ], hfg (fun i => (inner ℂ (e i) w).im) fun r i => by rw [hψ],
      sub_self]

end Rqc

end
