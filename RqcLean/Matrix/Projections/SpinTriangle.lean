import RqcLean.Matrix.Projections.Chain

/-!
# Three spin operators and the projections onto their kernels

Let `J₁, J₂, J₃` be symmetric operators on a finite-dimensional complex inner product space with `[J₁, J₂] = 2i J₃`
and its cyclic permutations. Let `E_a` be the orthogonal projection onto `ker J_a` and `H = Σ_a (1 - E_a)`.

## Main results

* **`SpinTriple.spinTriangle_sq_ge`**: `‖H x‖² ≥ (5/4) re ⟨x, H x⟩`. This is the first assertion of Lemma 3.4 of
  Z. Dong and X. Fan, arXiv:2609.40164;
* `SpinTriple.complSum_sq_ge`: the same for any symmetric projections whose fixed vectors are the kernels;
* `SpinTriple.norm_eigProjL_eq`: in spin `2k` the projection `E₃` multiplies norms on `ker J₁` by `C(2k, k) / 4^k`;
* `SpinTriple.exists_spin`: `E₃` vanishes on `ker J₁` in every spin that is not an even integer;
* `SpinTriple.words`: `E₁ E₃ E₁ = u² E₁` and `E₂ E₃ E₁ = u E₂ E₁` with `u = legendreZero k` in spin `2k`, and `u = 0` in
  the other spins;
* `SpinTriple.spinTriangle_eigenvalue`: the eigenvalues of `H` are among `3`, `2 - 2u`, `2 + u`.

Here spin `j` means the eigenspace of the Casimir operator `J₁² + J₂² + J₃²` for the value `4 j (j + 1)`, so spin `2k`
has the value `8 k (2k + 1)`. The number `legendreZero k = (-1)^k C(2k, k) / 4^k` is the value at zero of the Legendre
polynomial of degree `2k`. It is `-1/2` for `k = 1`, `3/8` for `k = 2`, and at most `3/8` in absolute value for `k ≥ 2`.

The proof uses no spherical harmonics. For `x` in `ker J₁` the operators `J₁ ± i J₂` give a two-term recursion between
the components of `x` in the eigenspaces of `J₃` for `μ` and `μ + 4`. Its solution is a product of two central binomial
coefficients, and the sums over all weights are the coefficients of `1 / (1 - 4x)` and `1 / √(1 - 16x²)`.
-/

noncomputable section

namespace Rqc

open Module.End Complex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Three symmetric operators with `[J₁, J₂] = 2i J₃`, `[J₂, J₃] = 2i J₁`, `[J₃, J₁] = 2i J₂`: twice the spin operators
of a unitary representation of `su(2)`. -/
structure SpinTriple (J₁ J₂ J₃ : V →ₗ[ℂ] V) : Prop where
  symm₁ : J₁.IsSymmetric
  symm₂ : J₂.IsSymmetric
  symm₃ : J₃.IsSymmetric
  comm₁₂ : ∀ x, J₁ (J₂ x) - J₂ (J₁ x) = (2 * I) • J₃ x
  comm₂₃ : ∀ x, J₂ (J₃ x) - J₃ (J₂ x) = (2 * I) • J₁ x
  comm₃₁ : ∀ x, J₃ (J₁ x) - J₁ (J₃ x) = (2 * I) • J₂ x

/-- The Casimir operator `J₁² + J₂² + J₃²`. -/
def casimir (J₁ J₂ J₃ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V := J₁ ∘ₗ J₁ + J₂ ∘ₗ J₂ + J₃ ∘ₗ J₃

theorem casimir_apply (J₁ J₂ J₃ : V →ₗ[ℂ] V) (x : V) :
    casimir J₁ J₂ J₃ x = J₁ (J₁ x) + J₂ (J₂ x) + J₃ (J₃ x) := rfl

theorem casimir_cyc (J₁ J₂ J₃ : V →ₗ[ℂ] V) : casimir J₂ J₃ J₁ = casimir J₁ J₂ J₃ := by
  unfold casimir; abel

namespace SpinTriple

variable {J₁ J₂ J₃ : V →ₗ[ℂ] V}

/-- Cyclic permutation of a spin triple. -/
theorem cyc (h : SpinTriple J₁ J₂ J₃) : SpinTriple J₂ J₃ J₁ :=
  ⟨h.symm₂, h.symm₃, h.symm₁, h.comm₂₃, h.comm₃₁, h.comm₁₂⟩

theorem isSymmetric_neg {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) : (-A).IsSymmetric := fun x y => by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA]

/-- Rotation by `π` about the first axis. -/
theorem flip (h : SpinTriple J₁ J₂ J₃) : SpinTriple J₁ (-J₂) (-J₃) where
  symm₁ := h.symm₁
  symm₂ := isSymmetric_neg h.symm₂
  symm₃ := isSymmetric_neg h.symm₃
  comm₁₂ x := by
    have := h.comm₁₂ x
    simp only [LinearMap.neg_apply, map_neg, smul_neg]
    rw [← this]; abel
  comm₂₃ x := by
    have := h.comm₂₃ x
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
    exact this
  comm₃₁ x := by
    have := h.comm₃₁ x
    simp only [LinearMap.neg_apply, map_neg, smul_neg]
    rw [← this]; abel

/-- Rotation by `π / 2` about the first axis. -/
theorem quarter (h : SpinTriple J₁ J₂ J₃) : SpinTriple J₁ (-J₃) J₂ where
  symm₁ := h.symm₁
  symm₂ := isSymmetric_neg h.symm₃
  symm₃ := h.symm₂
  comm₁₂ x := by
    have := h.comm₃₁ x
    simp only [LinearMap.neg_apply, map_neg]
    rw [← this]; abel
  comm₂₃ x := by
    have := h.comm₂₃ x
    simp only [LinearMap.neg_apply, map_neg]
    rw [← this]; abel
  comm₃₁ x := by
    have := h.comm₁₂ x
    simp only [LinearMap.neg_apply, smul_neg]
    rw [← this]; abel

theorem casimir_flip : casimir J₁ (-J₂) (-J₃) = casimir J₁ J₂ J₃ := by
  ext x; simp [casimir_apply]

theorem casimir_quarter : casimir J₁ (-J₃) J₂ = casimir J₁ J₂ J₃ := by
  ext x; simp only [casimir_apply, LinearMap.neg_apply, map_neg, neg_neg]; abel

theorem casimir_symm (h : SpinTriple J₁ J₂ J₃) : (casimir J₁ J₂ J₃).IsSymmetric := fun x y => by
  simp only [casimir_apply, inner_add_left, inner_add_right]
  rw [h.symm₁, h.symm₁, h.symm₂, h.symm₂, h.symm₃, h.symm₃]

/-- The Casimir operator commutes with `J₃`. -/
theorem casimir_comm₃ (h : SpinTriple J₁ J₂ J₃) (x : V) :
    casimir J₁ J₂ J₃ (J₃ x) = J₃ (casimir J₁ J₂ J₃ x) := by
  have a1 : J₁ (J₃ x) = J₃ (J₁ x) - (2 * I) • J₂ x := by rw [← h.comm₃₁ x]; abel
  have a2 : J₁ (J₃ (J₁ x)) = J₃ (J₁ (J₁ x)) - (2 * I) • J₂ (J₁ x) := by rw [← h.comm₃₁ (J₁ x)]; abel
  have a3 : J₂ (J₃ x) = J₃ (J₂ x) + (2 * I) • J₁ x := by rw [← h.comm₂₃ x]; abel
  have a4 : J₂ (J₃ (J₂ x)) = J₃ (J₂ (J₂ x)) + (2 * I) • J₁ (J₂ x) := by rw [← h.comm₂₃ (J₂ x)]; abel
  simp only [casimir_apply, map_add]
  rw [a1, a3, map_sub, map_add, map_smul, map_smul, a2, a4]
  abel

theorem casimir_comm₁ (h : SpinTriple J₁ J₂ J₃) (x : V) :
    casimir J₁ J₂ J₃ (J₁ x) = J₁ (casimir J₁ J₂ J₃ x) := by
  have := h.cyc.casimir_comm₃ x
  rwa [casimir_cyc] at this

theorem casimir_comm₂ (h : SpinTriple J₁ J₂ J₃) (x : V) :
    casimir J₁ J₂ J₃ (J₂ x) = J₂ (casimir J₁ J₂ J₃ x) := by
  have := h.cyc.cyc.casimir_comm₃ x
  rwa [casimir_cyc, casimir_cyc] at this

/-- For a Casimir eigenvector, `l ‖x‖² = ‖J₁ x‖² + ‖J₂ x‖² + ‖J₃ x‖²`. -/
theorem mul_norm_sq_of_casimir (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {x : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) : l * ‖x‖ ^ 2 = ‖J₁ x‖ ^ 2 + ‖J₂ x‖ ^ 2 + ‖J₃ x‖ ^ 2 := by
  have h1 : inner ℂ x (casimir J₁ J₂ J₃ x) = inner ℂ (J₁ x) (J₁ x) + inner ℂ (J₂ x) (J₂ x) + inner ℂ (J₃ x) (J₃ x) := by
    rw [h.symm₁, h.symm₂, h.symm₃, casimir_apply, inner_add_right, inner_add_right]
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h1
  apply Complex.ofReal_injective
  push_cast
  exact h1

end SpinTriple

section EigenProj

variable [FiniteDimensional ℂ V]

/-- The orthogonal projection onto the eigenspace of `A` for the real number `μ`. -/
def eigProjL (A : V →ₗ[ℂ] V) (μ : ℝ) : V →ₗ[ℂ] V := ((eigenspace A (μ : ℂ)).starProjection : V →L[ℂ] V)

theorem eigProjL_isSymmetricProjection (A : V →ₗ[ℂ] V) (μ : ℝ) : (eigProjL A μ).IsSymmetricProjection :=
  Submodule.isSymmetricProjection_starProjection _

theorem apply_eigProjL (A : V →ₗ[ℂ] V) (μ : ℝ) (x : V) : A (eigProjL A μ x) = (μ : ℂ) • eigProjL A μ x :=
  mem_eigenspace_iff.mp (Submodule.starProjection_apply_mem (eigenspace A (μ : ℂ)) x)

theorem eigProjL_eq_self {A : V →ₗ[ℂ] V} {μ : ℝ} {x : V} (hx : A x = (μ : ℂ) • x) : eigProjL A μ x = x :=
  Submodule.starProjection_eq_self_iff.mpr (mem_eigenspace_iff.mpr hx)

theorem inner_eigProjL_right {A : V →ₗ[ℂ] V} {μ : ℝ} {y : V} (hy : A y = (μ : ℂ) • y) (x : V) :
    inner ℂ y (eigProjL A μ x) = inner ℂ y x := by
  rw [← (eigProjL_isSymmetricProjection A μ).isSymmetric, eigProjL_eq_self hy]

/-- If `T` maps the eigenspace `(A, μ)` into `(B, ν)` and its adjoint `T'` maps `(B, ν)` into `(A, μ)`, then `T`
intertwines the two projections. -/
theorem eigProjL_intertwine {A B T T' : V →ₗ[ℂ] V} {μ ν : ℝ} (hadj : ∀ x y, inner ℂ (T x) y = inner ℂ x (T' y))
    (hT : ∀ x, A x = (μ : ℂ) • x → B (T x) = (ν : ℂ) • T x)
    (hT' : ∀ y, B y = (ν : ℂ) • y → A (T' y) = (μ : ℂ) • T' y) (x : V) :
    eigProjL B ν (T x) = T (eigProjL A μ x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_eigenspace_iff.mpr (hT _ (apply_eigProjL A μ x))) ?_
  intro w hw
  have hw' := hT' w (mem_eigenspace_iff.mp hw)
  rw [← map_sub, hadj, inner_sub_left, (eigProjL_isSymmetricProjection A μ).isSymmetric, eigProjL_eq_self hw', sub_self]

theorem eigProjL_comm {A B : V →ₗ[ℂ] V} (hB : B.IsSymmetric) (hAB : ∀ x, A (B x) = B (A x)) (μ : ℝ) (x : V) :
    eigProjL A μ (B x) = B (eigProjL A μ x) :=
  eigProjL_intertwine (T' := B) hB (fun y hy => by rw [hAB, hy, map_smul]) (fun y hy => by rw [hAB, hy, map_smul]) x

omit [FiniteDimensional ℂ V] in
theorem inner_eq_zero_of_eigen {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {μ ν : ℝ} (hμν : μ ≠ ν) {x y : V}
    (hx : A x = (μ : ℂ) • x) (hy : A y = (ν : ℂ) • y) : inner ℂ x y = 0 := by
  have h1 := hA x y
  rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : ((μ : ℂ) - ν) * inner ℂ x y = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hμν))

/-- A vector is the sum of its components in `s` if all other components vanish. -/
theorem eq_sum_eigProjL {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (x : V) (s : Finset ℝ)
    (hs : ∀ μ, μ ∉ s → eigProjL A μ x = 0) : x = ∑ μ ∈ s, eigProjL A μ x := by
  classical
  have key : x - ∑ μ ∈ s, eigProjL A μ x ∈ (⨆ μ, eigenspace A μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ y hy
    rcases eq_or_ne y 0 with h0 | h0
    · rw [h0, inner_zero_left]
    have hc := hA.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨hy, h0⟩)
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = μ := ⟨μ.re, Complex.conj_eq_iff_re.mp hc⟩
    have hy' : A y = (r : ℂ) • y := mem_eigenspace_iff.mp hy
    rw [inner_sub_right, inner_sum]
    have h1 : ∀ ν ∈ s, ν ≠ r → inner ℂ y (eigProjL A ν x) = 0 := fun ν _ hν =>
      inner_eq_zero_of_eigen hA (Ne.symm hν) hy' (apply_eigProjL A ν x)
    by_cases hr : r ∈ s
    · rw [Finset.sum_eq_single_of_mem r hr h1, inner_eigProjL_right hy', sub_self]
    · rw [Finset.sum_eq_zero fun ν hν => h1 ν hν fun e => hr (e ▸ hν), ← inner_eigProjL_right hy', hs r hr,
        inner_zero_right, sub_zero]
  rw [hA.orthogonalComplement_iSup_eigenspaces_eq_bot, Submodule.mem_bot] at key
  exact sub_eq_zero.mp key

/-- If every real eigenvalue `r` of a symmetric operator satisfies `c r ≤ r²`, then `c ⟨x, H x⟩ ≤ ‖H x‖²`. -/
theorem mul_re_inner_le_norm_sq_of_eigen {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) {c : ℝ}
    (hev : ∀ (r : ℝ) (x : V), x ≠ 0 → H x = (r : ℂ) • x → c * r ≤ r ^ 2) (x : V) :
    c * (inner ℂ x (H x)).re ≤ ‖H x‖ ^ 2 := by
  classical
  set b := hH.eigenvectorBasis rfl with hb
  set l := hH.eigenvalues rfl with hl
  have hHb : ∀ i, H (b i) = ((l i : ℝ) : ℂ) • b i := fun i => hH.apply_eigenvectorBasis rfl i
  have h1 : ∀ i, inner ℂ (b i) (H x) = ((l i : ℝ) : ℂ) * inner ℂ (b i) x := fun i => by
    rw [← hH, hHb, inner_smul_left, Complex.conj_ofReal]
  have hquad : (inner ℂ x (H x)).re = ∑ i, l i * ‖inner ℂ (b i) x‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner x (H x), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, ← inner_conj_symm x (b i), mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnorm : ‖H x‖ ^ 2 = ∑ i, l i ^ 2 * ‖inner ℂ (b i) x‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (H x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hev (l i) (b i) (b.orthonormal.ne_zero i) (hHb i)) (sq_nonneg _)

end EigenProj

namespace SpinTriple

variable [FiniteDimensional ℂ V] {J₁ J₂ J₃ : V →ₗ[ℂ] V}

omit [FiniteDimensional ℂ V] in
/-- `J₁ + i J₂` raises the eigenvalue of `J₃` by two. -/
theorem raise_eigen (h : SpinTriple J₁ J₂ J₃) {μ : ℝ} {x : V} (hx : J₃ x = (μ : ℂ) • x) :
    J₃ ((J₁ + I • J₂) x) = ((μ + 2 : ℝ) : ℂ) • (J₁ + I • J₂) x := by
  have a1 : J₃ (J₁ x) = J₁ (J₃ x) + (2 * I) • J₂ x := by rw [← h.comm₃₁ x]; abel
  have a2 : J₃ (J₂ x) = J₂ (J₃ x) - (2 * I) • J₁ x := by rw [← h.comm₂₃ x]; abel
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [a1, a2, hx, map_smul, map_smul]
  push_cast
  match_scalars <;> first | ring1 | linear_combination (-2 : ℂ) * I_mul_I

omit [FiniteDimensional ℂ V] in
/-- `J₁ - i J₂` lowers the eigenvalue of `J₃` by two. -/
theorem lower_eigen (h : SpinTriple J₁ J₂ J₃) {μ : ℝ} {x : V} (hx : J₃ x = (μ : ℂ) • x) :
    J₃ ((J₁ - I • J₂) x) = ((μ - 2 : ℝ) : ℂ) • (J₁ - I • J₂) x := by
  have h1 := h.flip.raise_eigen (μ := -μ) (x := x) (by rw [LinearMap.neg_apply, hx]; push_cast; rw [neg_smul])
  have h2 : J₁ + I • (-J₂) = J₁ - I • J₂ := by rw [smul_neg, sub_eq_add_neg]
  rw [h2, LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul] at h1
  rw [h1]; push_cast; ring_nf

omit [FiniteDimensional ℂ V] in
theorem raise_adj (h : SpinTriple J₁ J₂ J₃) (x y : V) :
    inner ℂ ((J₁ + I • J₂) x) y = inner ℂ x ((J₁ - I • J₂) y) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left, inner_sub_right,
    inner_smul_left, inner_smul_right, h.symm₁ x y, h.symm₂ x y, Complex.conj_I]
  ring

omit [FiniteDimensional ℂ V] in
theorem lower_adj (h : SpinTriple J₁ J₂ J₃) (x y : V) :
    inner ℂ ((J₁ - I • J₂) x) y = inner ℂ x ((J₁ + I • J₂) y) := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left, inner_add_right,
    inner_smul_left, inner_smul_right, h.symm₁ x y, h.symm₂ x y, Complex.conj_I]
  ring

theorem eigProjL_raise (h : SpinTriple J₁ J₂ J₃) (μ : ℝ) (x : V) :
    eigProjL J₃ (μ + 2) ((J₁ + I • J₂) x) = (J₁ + I • J₂) (eigProjL J₃ μ x) :=
  eigProjL_intertwine h.raise_adj (fun _ => h.raise_eigen)
    (fun y hy => by have := h.lower_eigen hy; rwa [add_sub_cancel_right] at this) x

theorem eigProjL_lower (h : SpinTriple J₁ J₂ J₃) (μ : ℝ) (x : V) :
    eigProjL J₃ (μ - 2) ((J₁ - I • J₂) x) = (J₁ - I • J₂) (eigProjL J₃ μ x) :=
  eigProjL_intertwine h.lower_adj (fun _ => h.lower_eigen)
    (fun y hy => by have := h.raise_eigen hy; rwa [sub_add_cancel] at this) x

omit [FiniteDimensional ℂ V] in
/-- Inner products of raised joint eigenvectors. -/
theorem inner_raise (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {x y : V} (hC : casimir J₁ J₂ J₃ y = (l : ℂ) • y)
    (hy : J₃ y = (μ : ℂ) • y) :
    inner ℂ ((J₁ + I • J₂) x) ((J₁ + I • J₂) y) = ((l - μ ^ 2 - 2 * μ : ℝ) : ℂ) * inner ℂ x y := by
  have h1 : (J₁ - I • J₂) ((J₁ + I • J₂) y) = ((l - μ ^ 2 - 2 * μ : ℝ) : ℂ) • y := by
    have a1 : J₁ (J₂ y) = J₂ (J₁ y) + (2 * I) • J₃ y := by rw [← h.comm₁₂ y]; abel
    have a2 : J₁ (J₁ y) = (l : ℂ) • y - J₂ (J₂ y) - J₃ (J₃ y) := by rw [← hC, casimir_apply]; abel
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul]
    rw [a1, a2, hy, map_smul, hy]
    push_cast
    match_scalars
    · linear_combination (2 * μ : ℂ) * I_mul_I
    · linear_combination (-1 : ℂ) * I_mul_I
    · ring
  rw [h.raise_adj, h1, inner_smul_right]

omit [FiniteDimensional ℂ V] in
/-- Inner products of lowered joint eigenvectors. -/
theorem inner_lower (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {x y : V} (hC : casimir J₁ J₂ J₃ y = (l : ℂ) • y)
    (hy : J₃ y = (μ : ℂ) • y) :
    inner ℂ ((J₁ - I • J₂) x) ((J₁ - I • J₂) y) = ((l - μ ^ 2 + 2 * μ : ℝ) : ℂ) * inner ℂ x y := by
  have h1 := h.flip.inner_raise (l := l) (μ := -μ) (x := x) (y := y) (by rw [casimir_flip, hC])
    (by rw [LinearMap.neg_apply, hy]; push_cast; rw [neg_smul])
  rw [smul_neg, ← sub_eq_add_neg] at h1
  rw [h1]; congr 2; ring

theorem casimir_eigProjL₃ (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {x : V} (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (μ : ℝ) :
    casimir J₁ J₂ J₃ (eigProjL J₃ μ x) = (l : ℂ) • eigProjL J₃ μ x := by
  rw [← eigProjL_comm h.casimir_symm (fun y => (h.casimir_comm₃ y).symm), hC, map_smul]

/-- A weight `μ` that occurs in the eigenspace of the Casimir operator for `l` satisfies `μ² + 2 |μ| ≤ l`. -/
theorem weight_le (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {x : V} (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x)
    (hμ : eigProjL J₃ μ x ≠ 0) : 0 ≤ l - μ ^ 2 - 2 * μ ∧ 0 ≤ l - μ ^ 2 + 2 * μ := by
  have hb : 0 < ‖eigProjL J₃ μ x‖ ^ 2 := by positivity
  have h1 := h.inner_raise (x := eigProjL J₃ μ x) (h.casimir_eigProjL₃ hC μ) (apply_eigProjL J₃ μ x)
  have h2 := h.inner_lower (x := eigProjL J₃ μ x) (h.casimir_eigProjL₃ hC μ) (apply_eigProjL J₃ μ x)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1 h2
  have h1' : ‖(J₁ + I • J₂) (eigProjL J₃ μ x)‖ ^ 2 = (l - μ ^ 2 - 2 * μ) * ‖eigProjL J₃ μ x‖ ^ 2 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_mul]; push_cast at h1 ⊢; exact h1
  have h2' : ‖(J₁ - I • J₂) (eigProjL J₃ μ x)‖ ^ 2 = (l - μ ^ 2 + 2 * μ) * ‖eigProjL J₃ μ x‖ ^ 2 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_mul]; push_cast at h2 ⊢; exact h2
  exact ⟨nonneg_of_mul_nonneg_left (h1' ▸ sq_nonneg _) hb, nonneg_of_mul_nonneg_left (h2' ▸ sq_nonneg _) hb⟩

/-- Recursion for the weight components of a vector `x` of `ker J₁` against a vector `y` with
`(J₁ - i J₂) y = -ε (J₁ + i J₂) y`; this holds with `ε = 1` on `ker J₁` and with `ε = -1` on `ker J₂`. -/
theorem weight_rec (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {x y : V} (hy : casimir J₁ J₂ J₃ y = (l : ℂ) • y)
    (h1 : J₁ x = 0) {ε : ℂ} (h2 : (J₁ - I • J₂) y = (-ε) • (J₁ + I • J₂) y) (μ : ℝ) :
    ((l - (μ + 4) ^ 2 + 2 * (μ + 4) : ℝ) : ℂ) * inner ℂ (eigProjL J₃ (μ + 4) x) (eigProjL J₃ (μ + 4) y) =
      ε * (((l - μ ^ 2 - 2 * μ : ℝ) : ℂ) * inner ℂ (eigProjL J₃ μ x) (eigProjL J₃ μ y)) := by
  have h3 : (J₁ - I • J₂) x = -(J₁ + I • J₂) x := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, h1]; abel
  rw [← h.inner_raise (h.casimir_eigProjL₃ hy μ) (apply_eigProjL J₃ μ y),
    ← h.inner_lower (h.casimir_eigProjL₃ hy (μ + 4)) (apply_eigProjL J₃ (μ + 4) y), ← h.eigProjL_raise, ← h.eigProjL_raise,
    ← h.eigProjL_lower, ← h.eigProjL_lower, h2, h3, show μ + 4 - 2 = μ + 2 by ring, map_neg, map_smul, inner_neg_left,
    inner_smul_right]
  ring

omit [FiniteDimensional ℂ V] in
theorem lower_of_ker₁ {y : V} (h1 : J₁ y = 0) : (J₁ - I • J₂) y = (-(1 : ℂ)) • (J₁ + I • J₂) y := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, h1, neg_smul, one_smul]; abel

omit [FiniteDimensional ℂ V] in
theorem lower_of_ker₂ {y : V} (h2 : J₂ y = 0) : (J₁ - I • J₂) y = (-(-1 : ℂ)) • (J₁ + I • J₂) y := by
  simp [h2]

/-- In `ker J₁`, a nonzero component at the weight `μ` that is not the highest one gives a nonzero component at
`μ + 4`. -/
theorem climb (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {x : V} (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (h1 : J₁ x = 0)
    (hμ : eigProjL J₃ μ x ≠ 0) (hl : l - μ ^ 2 - 2 * μ ≠ 0) : eigProjL J₃ (μ + 4) x ≠ 0 := by
  intro h0
  have r := h.weight_rec hC h1 (lower_of_ker₁ h1) μ
  rw [h0, inner_zero_left, mul_zero, one_mul] at r
  exact mul_ne_zero (by exact_mod_cast hl) (inner_self_ne_zero.mpr hμ) r.symm

/-- If the projection onto `ker J₃` does not vanish on a vector of `ker J₁` with Casimir value `l`, then the spin is an
even integer `2k`, that is, `l = 8 k (2 k + 1)`. -/
theorem exists_spin (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {x : V} (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (h1 : J₁ x = 0)
    (h0 : eigProjL J₃ 0 x ≠ 0) : ∃ k : ℕ, l = 8 * k * (2 * k + 1) := by
  by_contra hne
  push Not at hne
  have key : ∀ k : ℕ, eigProjL J₃ (4 * k) x ≠ 0 := fun k => by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := h.climb hC h1 ih (fun e => hne k (by linarith))
      rwa [show (4 * (k : ℝ) + 4) = 4 * ((k + 1 : ℕ) : ℝ) by push_cast; ring] at this
  obtain ⟨k, hk⟩ := exists_nat_gt l
  have h2 := (h.weight_le hC (key k)).1
  nlinarith [sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- In spin `2k` the weights of a vector of `ker J₁` are `4 i - 4 k` with `0 ≤ i ≤ 2 k`. -/
theorem weight_support (h : SpinTriple J₁ J₂ J₃) {k : ℕ} {l μ : ℝ} (hl : l = 8 * k * (2 * k + 1)) {x : V}
    (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (h1 : J₁ x = 0) (hμ : eigProjL J₃ μ x ≠ 0) :
    ∃ i ∈ Finset.range (2 * k + 1), (4 * i - 4 * k : ℝ) = μ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have bound : ∀ ν : ℝ, eigProjL J₃ ν x ≠ 0 → -(4 * k : ℝ) ≤ ν ∧ ν ≤ 4 * k := fun ν hν => by
    obtain ⟨a, b⟩ := h.weight_le hC hν
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ + 4 * n = 4 * k := by
    by_contra hne
    push Not at hne
    have key : ∀ n : ℕ, eigProjL J₃ (μ + 4 * n) x ≠ 0 := fun n => by
      induction n with
      | zero => simpa using hμ
      | succ n ih =>
        obtain ⟨b1, b2⟩ := bound _ ih
        have hlt := lt_of_le_of_ne b2 (hne n)
        have := h.climb hC h1 ih (by
          have e : l - (μ + 4 * n) ^ 2 - 2 * (μ + 4 * n) = (4 * k - (μ + 4 * n)) * (4 * k + 2 + (μ + 4 * n)) := by
            rw [hl]; ring
          rw [e]
          exact mul_ne_zero (by linarith) (by linarith))
        rwa [show μ + 4 * (n : ℝ) + 4 = μ + 4 * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at this
    have h2 := (bound _ (key (2 * k + 1))).2
    have h3 := (bound _ hμ).1
    push_cast at h2
    linarith
  have h3 := (bound _ hμ).1
  have hn2 : n ≤ 2 * k := by
    have : (n : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨2 * k - n, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.cast_sub hn2]; push_cast; linarith

end SpinTriple

section CentralBinom

open Finset

/-- `Σ_{i + j = n} ε^i C(2i, i) C(2j, j)`. -/
def cbSum (ε : ℂ) (n : ℕ) : ℂ := ∑ p ∈ antidiagonal n, ε ^ p.1 * (p.1.centralBinom * p.2.centralBinom)

theorem centralBinom_succ_cast (n : ℕ) :
    ((n : ℂ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem cbSum_aux (ε : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * cbSum ε (n + 1) =
      ∑ p ∈ antidiagonal n, (ε * (4 * p.1 + 2) + (4 * p.2 + 2)) *
        (ε ^ p.1 * (p.1.centralBinom * p.2.centralBinom)) := by
  have h1 : ((n : ℂ) + 1) * cbSum ε (n + 1) =
      ∑ p ∈ antidiagonal (n + 1), (p.1 : ℂ) * (ε ^ p.1 * (p.1.centralBinom * p.2.centralBinom)) +
      ∑ p ∈ antidiagonal (n + 1), (p.2 : ℂ) * (ε ^ p.1 * (p.1.centralBinom * p.2.centralBinom)) := by
    rw [cbSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have : (p.1 : ℂ) + p.2 = n + 1 := by exact_mod_cast mem_antidiagonal.mp hp
    rw [← this]; ring
  rw [h1, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have a := centralBinom_succ_cast p.1
  have b := centralBinom_succ_cast p.2
  rw [pow_succ]
  linear_combination ε ^ p.1 * ε * p.2.centralBinom * a + ε ^ p.1 * p.1.centralBinom * b

theorem cbSum_zero (ε : ℂ) : cbSum ε 0 = 1 := by simp [cbSum]

theorem cbSum_one (n : ℕ) : cbSum 1 n = 4 ^ n := by
  induction n with
  | zero => simp [cbSum_zero]
  | succ n ih =>
    have h1 := cbSum_aux 1 n
    have h2 : ∑ p ∈ antidiagonal n, ((1 : ℂ) * (4 * p.1 + 2) + (4 * p.2 + 2)) *
        (1 ^ p.1 * (p.1.centralBinom * p.2.centralBinom)) = 4 * (n + 1) * cbSum 1 n := by
      rw [cbSum, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have : (p.1 : ℂ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
      rw [← this]; ring
    rw [h2, ih] at h1
    have h3 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_left_cancel₀ h3 ?_
    rw [h1]; ring

theorem cbSum_neg_one_step (n : ℕ) : ((n : ℂ) + 2) * cbSum (-1) (n + 2) = 16 * (n + 1) * cbSum (-1) n := by
  have h1 := cbSum_aux (-1) (n + 1)
  have h2 : ∑ p ∈ antidiagonal (n + 1), ((-1 : ℂ) * (4 * p.1 + 2) + (4 * p.2 + 2)) *
      ((-1) ^ p.1 * (p.1.centralBinom * p.2.centralBinom)) = 16 * (n + 1) * cbSum (-1) n := by
    have e : ∀ p : ℕ × ℕ, ((-1 : ℂ) * (4 * p.1 + 2) + (4 * p.2 + 2)) *
        ((-1) ^ p.1 * (p.1.centralBinom * p.2.centralBinom)) =
        4 * ((p.2 : ℂ) * ((-1) ^ p.1 * (p.1.centralBinom * p.2.centralBinom))) -
        4 * ((p.1 : ℂ) * ((-1) ^ p.1 * (p.1.centralBinom * p.2.centralBinom))) := fun p => by ring
    simp only [e]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum,
      Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ =>
        (p.2 : ℂ) * ((-1) ^ p.1 * (p.1.centralBinom * p.2.centralBinom))),
      Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ =>
        (p.1 : ℂ) * ((-1) ^ p.1 * (p.1.centralBinom * p.2.centralBinom)))]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, cbSum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hn : (p.1 : ℂ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
    have a := centralBinom_succ_cast p.1
    have b := centralBinom_succ_cast p.2
    rw [pow_succ, ← hn]
    linear_combination 4 * (-1) ^ p.1 * p.2.centralBinom * a + 4 * (-1) ^ p.1 * p.1.centralBinom * b
  rw [h2] at h1
  push_cast at h1
  linear_combination h1

theorem cbSum_neg_one (k : ℕ) : cbSum (-1) (2 * k) = 4 ^ k * k.centralBinom := by
  induction k with
  | zero => simp [cbSum_zero]
  | succ k ih =>
    have h1 := cbSum_neg_one_step (2 * k)
    have h2 := centralBinom_succ_cast k
    have h3 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [ih] at h1
    push_cast at h1
    refine mul_left_cancel₀ h3 ?_
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
    linear_combination (1 / 2 : ℂ) * h1 - 4 ^ k * 4 * h2

/-- The value `(-1)^k C(2k, k) / 4^k` of the Legendre polynomial of degree `2k` at zero. -/
def legendreZero (k : ℕ) : ℝ := (-1) ^ k * k.centralBinom / 4 ^ k

theorem abs_legendreZero (k : ℕ) : |legendreZero k| = k.centralBinom / 4 ^ k := by
  rw [legendreZero, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k)]

theorem abs_legendreZero_succ_le (k : ℕ) : |legendreZero (k + 1)| ≤ |legendreZero k| := by
  have h1 : ((k : ℝ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h2 : (0 : ℝ) ≤ k.centralBinom := Nat.cast_nonneg _
  have h3 : ((k + 1).centralBinom : ℝ) ≤ 4 * k.centralBinom := by
    refine le_of_mul_le_mul_left (?_ : ((k : ℝ) + 1) * _ ≤ (k + 1) * _) (by positivity)
    rw [h1]; linarith
  rw [abs_legendreZero, abs_legendreZero, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 4 ^ k)]

/-- `|P_{2k}(0)| ≤ 3/8` for `k ≥ 2`. -/
theorem abs_legendreZero_le {k : ℕ} (hk : 2 ≤ k) : |legendreZero k| ≤ 3 / 8 := by
  induction k, hk using Nat.le_induction with
  | base => rw [abs_legendreZero, show Nat.centralBinom 2 = 6 from rfl]; norm_num
  | succ k _ ih => exact (abs_legendreZero_succ_le k).trans ih

theorem legendreZero_one : legendreZero 1 = -1 / 2 := by
  rw [legendreZero, show Nat.centralBinom 1 = 2 from rfl]; norm_num

/-- `-1/2 ≤ P_{2k}(0) ≤ 3/8` for `k ≥ 1`. -/
theorem legendreZero_bounds {k : ℕ} (hk : 1 ≤ k) : -1 / 2 ≤ legendreZero k ∧ legendreZero k ≤ 3 / 8 := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [legendreZero_one]; norm_num
  · have := abs_le.mp (abs_legendreZero_le hk)
    exact ⟨by linarith, this.2⟩

end CentralBinom

namespace SpinTriple

variable [FiniteDimensional ℂ V] {J₁ J₂ J₃ : V →ₗ[ℂ] V}

/-- The weight components in spin `2k`, solved from the lowest weight `-4k` upwards. -/
theorem weight_formula (h : SpinTriple J₁ J₂ J₃) {k : ℕ} {l : ℝ} (hl : l = 8 * k * (2 * k + 1)) {x y : V}
    (hy : casimir J₁ J₂ J₃ y = (l : ℂ) • y) (h1 : J₁ x = 0) {ε : ℂ}
    (h2 : (J₁ - I • J₂) y = (-ε) • (J₁ + I • J₂) y) (i j : ℕ) (hij : i + j = 2 * k) :
    ((2 * k).centralBinom : ℂ) * inner ℂ (eigProjL J₃ (4 * i - 4 * k) x) (eigProjL J₃ (4 * i - 4 * k) y) =
      ε ^ i * (i.centralBinom * j.centralBinom) *
        inner ℂ (eigProjL J₃ (4 * (0 : ℕ) - 4 * k) x) (eigProjL J₃ (4 * (0 : ℕ) - 4 * k) y) := by
  induction i generalizing j with
  | zero =>
    obtain rfl : j = 2 * k := by omega
    simp
  | succ i ih =>
    have r := h.weight_rec hy h1 h2 (4 * i - 4 * k)
    have ih := ih (j + 1) (by omega)
    have hk : (2 * k : ℂ) = i + 1 + j := by exact_mod_cast hij.symm
    have hkR : (2 * k : ℝ) = i + 1 + j := by exact_mod_cast hij.symm
    rw [show (4 * (i : ℝ) - 4 * k + 4) = 4 * ((i + 1 : ℕ) : ℝ) - 4 * k by push_cast; ring] at r
    have e1 : l - (4 * ((i + 1 : ℕ) : ℝ) - 4 * k) ^ 2 + 2 * (4 * ((i + 1 : ℕ) : ℝ) - 4 * k) =
        8 * (i + 1) * (2 * j + 1) := by
      have : (k : ℝ) = (i + 1 + j) / 2 := by linarith
      rw [hl, this]; push_cast; ring
    have e2 : l - (4 * (i : ℝ) - 4 * k) ^ 2 - 2 * (4 * (i : ℝ) - 4 * k) = 8 * (j + 1) * (2 * i + 1) := by
      have : (k : ℝ) = (i + 1 + j) / 2 := by linarith
      rw [hl, this]; ring
    rw [e1, e2] at r
    have a := centralBinom_succ_cast i
    have b := centralBinom_succ_cast j
    have n1 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have n2 : 2 * (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * j)
    refine mul_left_cancel₀ (mul_ne_zero n1 n2) ?_
    generalize inner ℂ (eigProjL J₃ (4 * ((i + 1 : ℕ) : ℝ) - 4 * k) x) (eigProjL J₃ (4 * ((i + 1 : ℕ) : ℝ) - 4 * k) y) = B
      at r ⊢
    generalize inner ℂ (eigProjL J₃ (4 * (i : ℝ) - 4 * k) x) (eigProjL J₃ (4 * (i : ℝ) - 4 * k) y) = A at r ih
    generalize inner ℂ (eigProjL J₃ (4 * ((0 : ℕ) : ℝ) - 4 * k) x) (eigProjL J₃ (4 * ((0 : ℕ) : ℝ) - 4 * k) y) = Z
      at ih ⊢
    push_cast at r
    rw [pow_succ]
    linear_combination ((2 * k).centralBinom : ℂ) / 8 * r + ε * (j + 1) * (2 * i + 1) * ih +
      ε ^ i * ε * i.centralBinom * Z * (2 * i + 1) * b - ε ^ i * ε * j.centralBinom * Z * (2 * j + 1) * a

/-- The component at weight zero in spin `2k`, against the full inner product. -/
theorem weight_zero (h : SpinTriple J₁ J₂ J₃) {k : ℕ} {l : ℝ} (hl : l = 8 * k * (2 * k + 1)) {x y : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (hy : casimir J₁ J₂ J₃ y = (l : ℂ) • y) (h1 : J₁ x = 0) {ε : ℂ}
    (h2 : (J₁ - I • J₂) y = (-ε) • (J₁ + I • J₂) y) :
    cbSum ε (2 * k) * inner ℂ (eigProjL J₃ 0 x) y = ε ^ k * (k.centralBinom : ℂ) ^ 2 * inner ℂ x y := by
  classical
  have hP : ∀ μ, inner ℂ (eigProjL J₃ μ x) (eigProjL J₃ μ y) = inner ℂ (eigProjL J₃ μ x) y := fun μ =>
    inner_eigProjL_right (apply_eigProjL J₃ μ x) y
  have hinj : Function.Injective fun i : ℕ => (4 * i - 4 * k : ℝ) := fun i j hij => by
    have : (i : ℝ) = j := by simp only at hij; linarith
    exact_mod_cast this
  have hsum := eq_sum_eigProjL h.symm₃ x ((Finset.range (2 * k + 1)).image fun i : ℕ => (4 * i - 4 * k : ℝ))
    fun μ hμ => by
      by_contra hne
      exact hμ (Finset.mem_image.mpr (h.weight_support hl hx h1 hne))
  rw [Finset.sum_image fun _ _ _ _ e => hinj e] at hsum
  have hxy : inner ℂ x y = ∑ i ∈ Finset.range (2 * k + 1), inner ℂ (eigProjL J₃ (4 * i - 4 * k) x) y := by
    conv_lhs => rw [hsum]
    rw [sum_inner]
  set Z := inner ℂ (eigProjL J₃ (4 * (0 : ℕ) - 4 * k) x) (eigProjL J₃ (4 * (0 : ℕ) - 4 * k) y) with hZ
  have hF := h.weight_formula hl hy h1 h2
  have t1 : ((2 * k).centralBinom : ℂ) * inner ℂ x y = cbSum ε (2 * k) * Z := by
    rw [hxy, Finset.mul_sum, cbSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hP]
    exact hF i (2 * k - i) (by have := Finset.mem_range.mp hi; omega)
  have t2 := hF k k (by ring)
  rw [sub_self, hP] at t2
  have hne : ((2 * k).centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero (2 * k)
  refine mul_left_cancel₀ hne ?_
  linear_combination cbSum ε (2 * k) * t2 - ε ^ k * (k.centralBinom : ℂ) ^ 2 * t1

/-- Spin `2k`, vectors `x, y` of `ker J₁`: `⟨E₃ x, y⟩ = P_{2k}(0)² ⟨x, y⟩`. -/
theorem inner_eigProjL₁₁ (h : SpinTriple J₁ J₂ J₃) {k : ℕ} {l : ℝ} (hl : l = 8 * k * (2 * k + 1)) {x y : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (hy : casimir J₁ J₂ J₃ y = (l : ℂ) • y) (h1 : J₁ x = 0) (h2 : J₁ y = 0) :
    inner ℂ (eigProjL J₃ 0 x) y = ((legendreZero k : ℝ) : ℂ) ^ 2 * inner ℂ x y := by
  have h3 := h.weight_zero hl hx hy h1 (lower_of_ker₁ h2)
  rw [cbSum_one, one_pow, one_mul] at h3
  have h4 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine mul_left_cancel₀ (pow_ne_zero (2 * k) (by norm_num : (4 : ℂ) ≠ 0)) ?_
  rw [h3, legendreZero]
  push_cast
  rw [div_pow, mul_pow, h4, one_mul, ← pow_mul, mul_comm k 2]
  field_simp

/-- Spin `2k`, `x` in `ker J₁` and `y` in `ker J₂`: `⟨E₃ x, y⟩ = P_{2k}(0) ⟨x, y⟩`. -/
theorem inner_eigProjL₁₂ (h : SpinTriple J₁ J₂ J₃) {k : ℕ} {l : ℝ} (hl : l = 8 * k * (2 * k + 1)) {x y : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (hy : casimir J₁ J₂ J₃ y = (l : ℂ) • y) (h1 : J₁ x = 0) (h2 : J₂ y = 0) :
    inner ℂ (eigProjL J₃ 0 x) y = ((legendreZero k : ℝ) : ℂ) * inner ℂ x y := by
  have h3 := h.weight_zero hl hx hy h1 (lower_of_ker₂ h2)
  rw [cbSum_neg_one] at h3
  have hne : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero k
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  refine mul_left_cancel₀ (mul_ne_zero h4 hne) ?_
  rw [h3, legendreZero]
  push_cast
  field_simp

/-- In spin `2k` the projection onto `ker J₃` multiplies norms on `ker J₁` by `|P_{2k}(0)| = C(2k, k) / 4^k`. -/
theorem norm_eigProjL_eq (h : SpinTriple J₁ J₂ J₃) {k : ℕ} {l : ℝ} (hl : l = 8 * k * (2 * k + 1)) {x : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (h1 : J₁ x = 0) :
    ‖eigProjL J₃ 0 x‖ = k.centralBinom / 4 ^ k * ‖x‖ := by
  have h2 := h.inner_eigProjL₁₁ hl hx hx h1 h1
  rw [← inner_eigProjL_right (apply_eigProjL J₃ 0 x), inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖eigProjL J₃ 0 x‖ ^ 2 = (|legendreZero k| * ‖x‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    apply Complex.ofReal_injective
    push_cast
    exact h2
  rw [← abs_legendreZero]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h3

theorem casimir_eigProjL₁ (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {x : V} (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (μ : ℝ) :
    casimir J₁ J₂ J₃ (eigProjL J₁ μ x) = (l : ℂ) • eigProjL J₁ μ x := by
  have := h.cyc.casimir_eigProjL₃ (l := l) (x := x) (by rw [casimir_cyc, hC]) μ
  rwa [casimir_cyc] at this

theorem casimir_eigProjL₂ (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {x : V} (hC : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (μ : ℝ) :
    casimir J₁ J₂ J₃ (eigProjL J₂ μ x) = (l : ℂ) • eigProjL J₂ μ x := by
  have := h.cyc.casimir_eigProjL₁ (l := l) (x := x) (by rw [casimir_cyc, hC]) μ
  rwa [casimir_cyc] at this

theorem apply_eigProjL_zero (A : V →ₗ[ℂ] V) (x : V) : A (eigProjL A 0 x) = 0 := by
  rw [apply_eigProjL, Complex.ofReal_zero, zero_smul]

theorem eigProjL_neg_zero (A : V →ₗ[ℂ] V) : eigProjL (-A) 0 = eigProjL A 0 := by
  ext x
  have := eigProjL_intertwine (A := A) (B := -A) (T := LinearMap.id) (T' := LinearMap.id) (μ := 0) (ν := 0)
    (fun _ _ => rfl) (fun y hy => by simpa using hy) (fun y hy => by simpa using hy) x
  simpa using this

/-- The parameter of a Casimir value `l`: `P_{2k}(0)` in spin `2k`, and `0` for every other value. -/
def IsOverlap (l u : ℝ) : Prop :=
  (∃ k : ℕ, l = 8 * k * (2 * k + 1) ∧ u = legendreZero k) ∨ ((∀ k : ℕ, l ≠ 8 * k * (2 * k + 1)) ∧ u = 0)

theorem exists_isOverlap (l : ℝ) : ∃ u, IsOverlap l u := by
  by_cases hk : ∃ k : ℕ, l = 8 * k * (2 * k + 1)
  · obtain ⟨k, hk⟩ := hk
    exact ⟨_, Or.inl ⟨k, hk, rfl⟩⟩
  · push Not at hk
    exact ⟨0, Or.inr ⟨hk, rfl⟩⟩

/-- `E₁ E₃ E₁ = u² E₁` and `E₂ E₃ E₁ = u E₂ E₁` on an eigenspace of the Casimir operator. -/
theorem words (h : SpinTriple J₁ J₂ J₃) {l u : ℝ} (hu : IsOverlap l u) {x : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) :
    eigProjL J₁ 0 (eigProjL J₃ 0 (eigProjL J₁ 0 x)) = ((u : ℂ) ^ 2) • eigProjL J₁ 0 x ∧
      eigProjL J₂ 0 (eigProjL J₃ 0 (eigProjL J₁ 0 x)) = (u : ℂ) • eigProjL J₂ 0 (eigProjL J₁ 0 x) := by
  have hw := h.casimir_eigProjL₁ hx 0
  have hw1 := apply_eigProjL_zero J₁ x
  rcases hu with ⟨k, hl, rfl⟩ | ⟨hl, rfl⟩
  · constructor
    · rw [← sub_eq_zero]
      set d := eigProjL J₁ 0 (eigProjL J₃ 0 (eigProjL J₁ 0 x)) - ((legendreZero k : ℂ) ^ 2) • eigProjL J₁ 0 x with hd
      have d1 : J₁ d = 0 := by rw [hd, map_sub, map_smul, apply_eigProjL_zero, apply_eigProjL_zero, smul_zero, sub_zero]
      have d2 : casimir J₁ J₂ J₃ d = (l : ℂ) • d := by
        rw [hd, map_sub, map_smul, h.casimir_eigProjL₁ (h.casimir_eigProjL₃ hw 0), hw, smul_sub, smul_comm]
      have key := h.inner_eigProjL₁₁ hl hw d2 hw1 d1
      have d3 : eigProjL J₁ 0 d = d := eigProjL_eq_self (by rw [d1, Complex.ofReal_zero, zero_smul])
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      conv_lhs => rw [hd]
      rw [← hd, inner_sub_left, (eigProjL_isSymmetricProjection J₁ 0).isSymmetric, d3, key, inner_smul_left]
      simp
    · rw [← sub_eq_zero]
      set d := eigProjL J₂ 0 (eigProjL J₃ 0 (eigProjL J₁ 0 x)) - (legendreZero k : ℂ) • eigProjL J₂ 0 (eigProjL J₁ 0 x)
        with hd
      have d1 : J₂ d = 0 := by rw [hd, map_sub, map_smul, apply_eigProjL_zero, apply_eigProjL_zero, smul_zero, sub_zero]
      have d2 : casimir J₁ J₂ J₃ d = (l : ℂ) • d := by
        rw [hd, map_sub, map_smul, h.casimir_eigProjL₂ (h.casimir_eigProjL₃ hw 0), h.casimir_eigProjL₂ hw, smul_sub,
          smul_comm]
      have key := h.inner_eigProjL₁₂ hl hw d2 hw1 d1
      have d3 : eigProjL J₂ 0 d = d := eigProjL_eq_self (by rw [d1, Complex.ofReal_zero, zero_smul])
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      conv_lhs => rw [hd]
      rw [← hd, inner_sub_left, inner_smul_left, (eigProjL_isSymmetricProjection J₂ 0).isSymmetric,
        (eigProjL_isSymmetricProjection J₂ 0).isSymmetric, d3, key]
      simp
  · have h0 : eigProjL J₃ 0 (eigProjL J₁ 0 x) = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := h.exists_spin hw hw1 hne
      exact hl k hk
    have h0' : eigProjL J₂ 0 (eigProjL J₁ 0 x) = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := h.quarter.exists_spin (l := l) (by rw [casimir_quarter, hw]) hw1 hne
      exact hl k hk
    simp [h0, h0']

end SpinTriple

/-- The sum of the three orthogonal projections onto `ker J₁`, `ker J₂`, `ker J₃`. -/
def kerSum [FiniteDimensional ℂ V] (J₁ J₂ J₃ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  eigProjL J₁ 0 + eigProjL J₂ 0 + eigProjL J₃ 0

/-- The triangle operator `(1 - E₁) + (1 - E₂) + (1 - E₃)`, where `E_a` is the orthogonal projection onto `ker J_a`. -/
def spinTriangle [FiniteDimensional ℂ V] (J₁ J₂ J₃ : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (LinearMap.id - eigProjL J₁ 0) + (LinearMap.id - eigProjL J₂ 0) + (LinearMap.id - eigProjL J₃ 0)

namespace SpinTriple

variable [FiniteDimensional ℂ V] {J₁ J₂ J₃ : V →ₗ[ℂ] V}

theorem spinTriangle_apply (x : V) : spinTriangle J₁ J₂ J₃ x = (3 : ℂ) • x - kerSum J₁ J₂ J₃ x := by
  simp only [spinTriangle, kerSum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
  module

/-- The cubic relation `S (S - (1 + 2u)) (S - (1 - u)) = 0` for `S = E₁ + E₂ + E₃` on an eigenspace of the Casimir
operator. -/
theorem kerSum_cubic (h : SpinTriple J₁ J₂ J₃) {l u : ℝ} (hu : IsOverlap l u) {x : V}
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) :
    kerSum J₁ J₂ J₃ (kerSum J₁ J₂ J₃ (kerSum J₁ J₂ J₃ x)) =
      ((2 : ℂ) + u) • kerSum J₁ J₂ J₃ (kerSum J₁ J₂ J₃ x) - ((1 : ℂ) + u - 2 * u ^ 2) • kerSum J₁ J₂ J₃ x := by
  have hx' : casimir J₂ J₃ J₁ x = (l : ℂ) • x := by rw [casimir_cyc, hx]
  have hx'' : casimir J₃ J₁ J₂ x = (l : ℂ) • x := by rw [casimir_cyc, hx']
  obtain ⟨a1, a2⟩ := h.words hu hx
  obtain ⟨a3, a4⟩ := h.cyc.words hu hx'
  obtain ⟨a5, a6⟩ := h.cyc.cyc.words hu hx''
  obtain ⟨b1, b2⟩ := h.quarter.words hu (x := x) (by rw [casimir_quarter, hx])
  obtain ⟨b3, b4⟩ := h.cyc.quarter.words hu (x := x) (by rw [casimir_quarter, hx'])
  obtain ⟨b5, b6⟩ := h.cyc.cyc.quarter.words hu (x := x) (by rw [casimir_quarter, hx''])
  rw [eigProjL_neg_zero] at b2 b4 b6
  have i1 := fun y => symProj_idem (eigProjL_isSymmetricProjection J₁ 0) y
  have i2 := fun y => symProj_idem (eigProjL_isSymmetricProjection J₂ 0) y
  have i3 := fun y => symProj_idem (eigProjL_isSymmetricProjection J₃ 0) y
  simp only [kerSum, LinearMap.add_apply, map_add, i1, i2, i3, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]
  module

/-- An eigenvalue of `H = (1 - E₁) + (1 - E₂) + (1 - E₃)` on the eigenspace of the Casimir operator with parameter `u`
is `3`, `2 - 2u` or `2 + u`. -/
theorem spinTriangle_eigenvalue (h : SpinTriple J₁ J₂ J₃) {l u r : ℝ} (hu : IsOverlap l u) {x : V} (h0 : x ≠ 0)
    (hx : casimir J₁ J₂ J₃ x = (l : ℂ) • x) (hr : spinTriangle J₁ J₂ J₃ x = (r : ℂ) • x) :
    r = 3 ∨ r = 2 - 2 * u ∨ r = 2 + u := by
  have hS : kerSum J₁ J₂ J₃ x = (3 - r : ℂ) • x := by
    rw [sub_smul, ← hr, spinTriangle_apply]; abel
  have h1 := h.kerSum_cubic hu hx
  simp only [hS, map_smul, smul_smul, ← sub_smul] at h1
  have h2 := smul_left_injective ℂ h0 h1
  have h3 : ((3 - r) * ((2 - 2 * u - r) * (2 + u - r)) : ℝ) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · left; linarith
  rcases mul_eq_zero.mp h4 with h5 | h5
  · right; left; linarith
  · right; right; linarith

theorem spinTriangle_symm : (spinTriangle J₁ J₂ J₃).IsSymmetric := by
  have h1 : ∀ A : V →ₗ[ℂ] V, (LinearMap.id - eigProjL A 0 : V →ₗ[ℂ] V).IsSymmetric := fun A =>
    LinearMap.IsSymmetric.id.sub (eigProjL_isSymmetricProjection A 0).isSymmetric
  exact ((h1 J₁).add (h1 J₂)).add (h1 J₃)

theorem spinTriangle_casimir_comm (h : SpinTriple J₁ J₂ J₃) (x : V) :
    casimir J₁ J₂ J₃ (spinTriangle J₁ J₂ J₃ x) = spinTriangle J₁ J₂ J₃ (casimir J₁ J₂ J₃ x) := by
  simp only [spinTriangle_apply, kerSum, LinearMap.add_apply, map_sub, map_add, map_smul]
  rw [eigProjL_comm h.casimir_symm (fun y => (h.casimir_comm₁ y).symm),
    eigProjL_comm h.casimir_symm (fun y => (h.casimir_comm₂ y).symm),
    eigProjL_comm h.casimir_symm (fun y => (h.casimir_comm₃ y).symm)]

/-- Every eigenvalue of the triangle operator is `0` or at least `5/4`. -/
theorem spinTriangle_eigenvalue_ge (h : SpinTriple J₁ J₂ J₃) {r : ℝ} {x : V} (h0 : x ≠ 0)
    (hr : spinTriangle J₁ J₂ J₃ x = (r : ℂ) • x) : r = 0 ∨ 5 / 4 ≤ r := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, eigProjL (casimir J₁ J₂ J₃) l x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h0 (by simpa using eq_sum_eigProjL h.casimir_symm x ∅ fun μ _ => hne μ)
  set z := eigProjL (casimir J₁ J₂ J₃) l x with hz
  have hzC : casimir J₁ J₂ J₃ z = (l : ℂ) • z := apply_eigProjL _ l x
  have hzr : spinTriangle J₁ J₂ J₃ z = (r : ℂ) • z := by
    rw [hz, ← eigProjL_comm spinTriangle_symm h.spinTriangle_casimir_comm, hr, map_smul]
  by_cases hl0 : l = 0
  · left
    have h1 := h.mul_norm_sq_of_casimir hzC
    rw [hl0, zero_mul] at h1
    have e : ∀ A : V →ₗ[ℂ] V, ‖A z‖ ^ 2 = 0 → eigProjL A 0 z = z := fun A hA =>
      eigProjL_eq_self (by
        rw [Complex.ofReal_zero, zero_smul]
        exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hA))
    have p1 := sq_nonneg ‖J₁ z‖
    have p2 := sq_nonneg ‖J₂ z‖
    have p3 := sq_nonneg ‖J₃ z‖
    have h2 : spinTriangle J₁ J₂ J₃ z = 0 := by
      simp only [spinTriangle, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [e J₁ (by linarith), e J₂ (by linarith), e J₃ (by linarith)]
      simp
    rw [h2] at hzr
    exact_mod_cast (smul_eq_zero.mp hzr.symm).resolve_right hl
  · right
    obtain ⟨u, hu⟩ := exists_isOverlap l
    have hb : -1 / 2 ≤ u ∧ u ≤ 3 / 8 := by
      rcases hu with ⟨k, hk, rfl⟩ | ⟨-, rfl⟩
      · refine legendreZero_bounds (Nat.one_le_iff_ne_zero.mpr fun e => hl0 ?_)
        rw [hk, e]; simp
      · norm_num
    rcases h.spinTriangle_eigenvalue hu hl hzC hzr with h1 | h1 | h1
    · rw [h1]; norm_num
    · rw [h1]; linarith [hb.2]
    · rw [h1]; linarith [hb.1]

/-- **The triangle bound** `H² ≥ (5/4) H` for `H = (1 - E₁) + (1 - E₂) + (1 - E₃)`, where `E_a` is the orthogonal
projection onto `ker J_a`. -/
theorem spinTriangle_sq_ge (h : SpinTriple J₁ J₂ J₃) (x : V) :
    5 / 4 * (inner ℂ x (spinTriangle J₁ J₂ J₃ x)).re ≤ ‖spinTriangle J₁ J₂ J₃ x‖ ^ 2 := by
  refine mul_re_inner_le_norm_sq_of_eigen spinTriangle_symm (fun r y hy hr => ?_) x
  rcases h.spinTriangle_eigenvalue_ge hy hr with h1 | h1
  · rw [h1]; norm_num
  · nlinarith

theorem eq_eigProjL_zero {A P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (hA : ∀ x, P x = x ↔ A x = 0) :
    P = eigProjL A 0 := by
  ext x
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_eigenspace_iff.mpr ?_) fun w hw => ?_).symm
  · rw [(hA _).mp (symProj_idem hP x), Complex.ofReal_zero, zero_smul]
  · have hw' : P w = w := (hA w).mpr (by simpa using mem_eigenspace_iff.mp hw)
    rw [inner_sub_left, hP.isSymmetric, hw', sub_self]

/-- The triangle bound for symmetric projections `P_a` whose fixed vectors are the kernels of the `J_a`. -/
theorem complSum_sq_ge (h : SpinTriple J₁ J₂ J₃) {P : Fin 3 → V →ₗ[ℂ] V} (hP : ∀ a, (P a).IsSymmetricProjection)
    (h1 : ∀ x, P 0 x = x ↔ J₁ x = 0) (h2 : ∀ x, P 1 x = x ↔ J₂ x = 0) (h3 : ∀ x, P 2 x = x ↔ J₃ x = 0) (x : V) :
    5 / 4 * (inner ℂ x (complSum P x)).re ≤ ‖complSum P x‖ ^ 2 := by
  have e : complSum P = spinTriangle J₁ J₂ J₃ := by
    rw [complSum, Fin.sum_univ_three, eq_eigProjL_zero (hP 0) h1, eq_eigProjL_zero (hP 1) h2, eq_eigProjL_zero (hP 2) h3,
      spinTriangle]
  rw [e]
  exact h.spinTriangle_sq_ge x

end SpinTriple

end Rqc

end
