import RqcLean.Matrix.HilbertSchmidt.Projection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of powers of linear maps

## Main results

* `trace_pow_eq_of_intertwine`: two linear maps related by an intertwiner `ξ` have the same traces of powers, if one
  vanishes on the kernel of `ξ` and the other maps into its range;
* `sum_finrank_mul_pow_le_trace`: for a positive operator the sum of `(multiplicity of μ) * μ ^ k` over a finite set of
  real numbers `μ` is at most the trace of the `k`-th power;
* `card_le_finrank_eigenspace`: an independent family of eigenvectors bounds the multiplicity from below;
* `trace_eq_sum_single`: the trace of a linear map on matrices as a sum over the matrix units;
* `trace_hsOp_pow`: a linear map on matrices and its vectorisation `hsOp` have the same traces of powers.
-/

open Matrix

noncomputable section

namespace Rqc

/-- Let `ξ` intertwine `T` and `S`, let `T` vanish on the kernel of `ξ`, and let `S` map into the range of `ξ`. Then
`T ^ k` and `S ^ k` have the same trace for every `k ≥ 1`. -/
theorem trace_pow_eq_of_intertwine {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {T : V →ₗ[K] V} {S : W →ₗ[K] W} (ξ : V →ₗ[K] W)
    (h : ∀ v, ξ (T v) = S (ξ v)) (hker : ∀ v, ξ v = 0 → T v = 0) (hran : ∀ w, S w ∈ LinearMap.range ξ)
    {k : ℕ} (hk : 1 ≤ k) : LinearMap.trace K V (T ^ k) = LinearMap.trace K W (S ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow : ∀ v, ξ ((T ^ (m + 1)) v) = (S ^ (m + 1)) (ξ v) := fun v => by
    generalize m + 1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  have hran' : ∀ w, (S ^ (m + 1)) w ∈ LinearMap.range ξ := fun w => by
    rw [pow_succ', Module.End.mul_apply]
    exact hran _
  obtain ⟨g, hg⟩ := ξ.rangeRestrict.exists_rightInverse_of_surjective ξ.range_rangeRestrict
  let M : W →ₗ[K] V := g ∘ₗ (S ^ (m + 1)).codRestrict (LinearMap.range ξ) hran'
  have hM : ∀ w, ξ (M w) = (S ^ (m + 1)) w := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hg ((S ^ (m + 1)).codRestrict (LinearMap.range ξ) hran' w))
  have hS : S ^ (m + 1) = ξ ∘ₗ M := LinearMap.ext fun w => (hM w).symm
  have hD : IsNilpotent (M ∘ₗ ξ - T ^ (m + 1)) := by
    refine ⟨2, LinearMap.ext fun v => ?_⟩
    have h1 : ξ ((M ∘ₗ ξ - T ^ (m + 1)) v) = 0 := by
      rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hM, hpow, sub_self]
    rw [sq, Module.End.mul_apply]
    generalize (M ∘ₗ ξ - T ^ (m + 1)) v = w at h1
    rw [LinearMap.sub_apply, LinearMap.comp_apply, h1, map_zero, pow_succ, Module.End.mul_apply, hker w h1, map_zero,
      sub_zero, LinearMap.zero_apply]
  have h0 := (LinearMap.isNilpotent_trace_of_isNilpotent hD).eq_zero
  rw [map_sub, sub_eq_zero] at h0
  rw [hS, LinearMap.trace_comp_comm', h0]

/-- For a symmetric operator with `re ⟪v, S v⟫ ≥ 0`, the sum of `(multiplicity of μ) * μ ^ k` over any finite set of
real numbers `μ` is at most the trace of `S ^ k`. -/
theorem sum_finrank_mul_pow_le_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {S : V →ₗ[ℂ] V} (hS : S.IsSymmetric) (hpos : ∀ v, 0 ≤ (inner ℂ v (S v)).re) (M : Finset ℝ) (k : ℕ) :
    ∑ μ ∈ M, (Module.finrank ℂ (Module.End.eigenspace S (μ : ℂ)) : ℝ) * μ ^ k ≤
      (LinearMap.trace ℂ V (S ^ k)).re := by
  classical
  set l := hS.eigenvalues rfl
  set b := hS.eigenvectorBasis rfl
  have hb : ∀ i, S (b i) = (l i : ℂ) • b i := hS.apply_eigenvectorBasis rfl
  have hbk : ∀ i, (S ^ k) (b i) = ((l i ^ k : ℝ) : ℂ) • b i := fun i => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hb, smul_smul]
      push_cast
      rw [pow_succ]
  have hinner : ∀ i (c : ℝ), (inner ℂ (b i) ((c : ℂ) • b i)).re = c := fun i c => by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
    simp
  have hl : ∀ i, 0 ≤ l i := fun i => by
    have h := hpos (b i)
    rwa [hb, hinner] at h
  have htr : (LinearMap.trace ℂ V (S ^ k)).re = ∑ i, l i ^ k := by
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hbk, hinner]
  have hcard : ∀ μ : ℝ, Module.finrank ℂ (Module.End.eigenspace S (μ : ℂ)) =
      (Finset.univ.filter fun i => l i = μ).card := fun μ => by
    rw [← hS.card_filter_eigenvalues_eq rfl (μ : ℂ)]
    congr 1
    ext i
    simp [l]
  rw [htr]
  calc ∑ μ ∈ M, (Module.finrank ℂ (Module.End.eigenspace S (μ : ℂ)) : ℝ) * μ ^ k
      = ∑ μ ∈ M, ∑ i ∈ (Finset.univ.filter fun i => l i ∈ M) with l i = μ, l i ^ k := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [Finset.filter_filter, hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i hi => ?_
        · exact ⟨fun h => ⟨h ▸ hμ, h⟩, And.right⟩
        · rw [(Finset.mem_filter.1 hi).2.2]
    _ = ∑ i with l i ∈ M, l i ^ k := Finset.sum_fiberwise_of_maps_to (fun i hi => (Finset.mem_filter.1 hi).2) _
    _ ≤ ∑ i, l i ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => pow_nonneg (hl i) k

/-- An independent family of eigenvectors bounds the dimension of the eigenspace from below. -/
theorem card_le_finrank_eigenspace {K V κ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype κ] {S : V →ₗ[K] V} {μ : K} {v : κ → V} (hv : LinearIndependent K v) (h : ∀ i, S (v i) = μ • v i) :
    Fintype.card κ ≤ Module.finrank K (Module.End.eigenspace S μ) := by
  let w : κ → Module.End.eigenspace S μ := fun i => ⟨v i, Module.End.mem_eigenspace_iff.2 (h i)⟩
  exact (LinearIndependent.of_comp (Module.End.eigenspace S μ).subtype (v := w) hv).fintype_card_le_finrank

/-- The trace of a linear map on matrices, as a sum over the matrix units. -/
theorem trace_eq_sum_single {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (f : Matrix m n K →ₗ[K] Matrix m n K) :
    LinearMap.trace K _ f = ∑ p : m × n, f (Matrix.single p.1 p.2 1) p.1 p.2 := by
  rw [LinearMap.trace_eq_matrix_trace K (Matrix.stdBasis K m n), Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  rfl

/-- A linear map on matrices and the operator `hsOp S` on `EuclideanSpace ℂ (ι × ι)` have the same traces of powers. -/
theorem trace_hsOp_pow {ι : Type*} [Fintype ι] (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (k : ℕ) :
    LinearMap.trace ℂ _ (hsOp S ^ k) = LinearMap.trace ℂ _ (S ^ k) := by
  classical
  have h : hsOp S ^ k = vecE.conj (S ^ k) := LinearMap.ext fun v => by
    obtain ⟨X, rfl⟩ := vecE.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hsOp_vecE]
  rw [h, LinearMap.trace_conj']

end Rqc

end
