import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RqcLean.Matrix.HilbertSchmidt.Projection

/-!
# Tools for chains of projections

For symmetric projections `P₀, …, P_{N−1}` on a finite-dimensional complex inner product space, the operator
`Σᵢ (1 − Pᵢ)` is nonnegative and its kernel is the space of common fixed vectors. This file collects what is used to
bound its smallest nonzero eigenvalue from below, and the largest eigenvalue of a path. The gap of a chain in which
non-neighbours commute follows from the bound on the even and odd members in `Matrix/Projections/EvenOddChain`
together with `Matrix/Projections/TwoLayers`.

## Main results

* `symProj_norm_cross_le`: if `P a = a` and `‖P' a‖ ≤ η ‖a‖`, then `‖(1 − P) P' a‖ ≤ η ‖(1 − P') a‖`;
* `gap_of_eigenvalues_ge`, `gap_of_sq_ge`: `H ≥ 0` and `H² ≥ c H` give `H ≥ c (1 − F)` if `F` fixes `ker H`;
* `complSum_isPositive`, `fixed_of_complSum_eq_zero`: the operator `Σᵢ (1 − Pᵢ)` and its kernel;
* `sum_neighbour_mul_le_cos`: `Σ_{i + 1 = j} aᵢ aⱼ ≤ cos (π / (N + 1)) Σᵢ aᵢ²`.

The cosine comes from the adjacency matrix of a path with `N` vertices, whose largest eigenvalue is
`2 cos (π / (N + 1))`.
-/

noncomputable section

namespace Rqc

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A symmetric projection is idempotent, pointwise form. -/
theorem symProj_idem {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) : P (P x) = P x :=
  LinearMap.congr_fun hP.isIdempotentElem x

/-- The quadratic form of `1 − P` is `‖(1 − P) x‖²`. -/
theorem symProj_re_inner_sub {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) :
    (inner ℂ x (x - P x)).re = ‖x - P x‖ ^ 2 := by
  have h0 : inner ℂ (P x) (x - P x) = 0 := by
    rw [hP.isSymmetric, map_sub, symProj_idem hP, sub_self, inner_zero_right]
  have h1 : inner ℂ (x - P x) (x - P x) = inner ℂ x (x - P x) := by
    rw [inner_sub_left, h0, sub_zero]
  rw [← h1]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (x - P x)

/-- The quadratic form of `P` is `‖P x‖²`. -/
theorem symProj_re_inner {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) :
    (inner ℂ x (P x)).re = ‖P x‖ ^ 2 := by
  have h1 : inner ℂ (P x) (P x) = inner ℂ x (P x) := by
    rw [hP.isSymmetric, symProj_idem hP]
  rw [← h1]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P x)

/-- `‖(1 − P) x‖ ≤ ‖x‖`. -/
theorem symProj_norm_sub_le {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) : ‖x - P x‖ ≤ ‖x‖ := by
  have h1 := symProj_re_inner_sub hP x
  have h2 : (inner ℂ x (x - P x)).re ≤ ‖x‖ * ‖x - P x‖ := re_inner_le_norm (𝕜 := ℂ) x (x - P x)
  by_contra h
  push Not at h
  have h3 := norm_nonneg x
  nlinarith [mul_pos (lt_of_le_of_lt h3 h) (sub_pos.2 h)]

/-- If `P` and `Q` commute, then `re ⟨(1 − P) x, (1 − Q) x⟩ ≥ 0`. -/
theorem symProj_inner_sub_nonneg_of_comm {P Q : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hQ : Q.IsSymmetricProjection) (hPQ : ∀ x, P (Q x) = Q (P x)) (x : V) :
    0 ≤ (inner ℂ (x - P x) (x - Q x)).re := by
  have h0 : inner ℂ (x - P x) (Q (x - Q x)) = 0 := by
    rw [map_sub, symProj_idem hQ, sub_self, inner_zero_right]
  have h1 : inner ℂ (x - P x) (x - Q x) = inner ℂ ((x - Q x) - P (x - Q x)) (x - Q x) := by
    have e : (x - Q x) - P (x - Q x) = (x - P x) - Q (x - P x) := by
      simp only [map_sub, hPQ]
      abel
    rw [e, inner_sub_left (x - P x), hQ.isSymmetric, h0, sub_zero]
  have h2 : (inner ℂ ((x - Q x) - P (x - Q x)) (x - Q x)).re = (inner ℂ (x - Q x) ((x - Q x) - P (x - Q x))).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [h1, h2, symProj_re_inner_sub hP]
  positivity

/-- `‖x − P x‖² = ‖x‖² − ‖P x‖²` for a symmetric projection. -/
theorem symProj_norm_sq_sub {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) :
    ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  have h : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [← symProj_re_inner_sub hP, inner_sub_right, Complex.sub_re, symProj_re_inner hP, h]

/-! ### Two projections -/

/-- Let `P a = a` and `‖P' a‖ ≤ η ‖a‖`. Then `‖(1 − P) P' a‖ ≤ η ‖(1 − P') a‖`. -/
theorem symProj_norm_cross_le {P P' : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (hP' : P'.IsSymmetricProjection)
    {η : ℝ} (hη : 0 ≤ η) {a : V} (ha : P a = a) (hle : ‖P' a‖ ≤ η * ‖a‖) :
    ‖P' a - P (P' a)‖ ≤ η * ‖a - P' a‖ := by
  have h1 := symProj_norm_sq_sub hP (P' a)
  have h2 := symProj_norm_sq_sub hP' a
  -- `‖P' a‖² = re ⟨a, P P' a⟩ ≤ ‖a‖ ‖P P' a‖`
  have h3 : ‖P' a‖ ^ 2 ≤ ‖a‖ * ‖P (P' a)‖ := by
    have e : inner ℂ a (P (P' a)) = inner ℂ a (P' a) := by rw [← hP.isSymmetric, ha]
    rw [← symProj_re_inner hP', ← e]
    exact re_inner_le_norm (𝕜 := ℂ) a (P (P' a))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, h1, h2]
  have h4 : 0 ≤ ‖a‖ ^ 2 - ‖P' a‖ ^ 2 := by rw [← h2]; positivity
  have h5 := norm_nonneg a
  have h6 := norm_nonneg (P' a)
  have h7 := norm_nonneg (P (P' a))
  generalize ‖a‖ = A at *
  generalize ‖P' a‖ = s at *
  generalize ‖P (P' a)‖ = m at *
  rcases h5.eq_or_lt with h | h
  · subst h
    have : s = 0 := le_antisymm (by simpa using hle) h6
    subst this
    nlinarith only [sq_nonneg m]
  · have k1 : (s ^ 2) ^ 2 ≤ (A * m) ^ 2 := pow_le_pow_left₀ (sq_nonneg s) h3 2
    have k2 : s ^ 2 ≤ (η * A) ^ 2 := pow_le_pow_left₀ h6 hle 2
    have k3 := mul_le_mul_of_nonneg_right k2 h4
    refine le_of_mul_le_mul_left (a := A ^ 2) ?_ (by positivity)
    nlinarith only [k1, k3]

/-! ### From `H² ≥ c H` to a gap -/

section FiniteDim

variable [FiniteDimensional ℂ V]

/-- Let `H` be symmetric with every eigenvalue equal to `0` or at least `c ≥ 0`, and let the symmetric projection `F`
fix the kernel of `H`. Then `H ≥ c (1 − F)`. -/
theorem gap_of_eigenvalues_ge {H F : V →ₗ[ℂ] V} (hH : H.IsSymmetric) (hF : F.IsSymmetricProjection)
    (hker : ∀ x, H x = 0 → F x = x) {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ i, hH.eigenvalues rfl i = 0 ∨ c ≤ hH.eigenvalues rfl i) (x : V) :
    c * (inner ℂ x (x - F x)).re ≤ (inner ℂ x (H x)).re := by
  classical
  set b := hH.eigenvectorBasis rfl with hb
  set l := hH.eigenvalues rfl with hl
  have hHb : ∀ i, H (b i) = ((l i : ℝ) : ℂ) • b i := fun i => hH.apply_eigenvectorBasis rfl i
  -- the kernel component of `x`
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ i, (if l i = 0 then inner ℂ (b i) x else 0) • b i := ⟨_, rfl⟩
  have hHz : H z = 0 := by
    rw [hz, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hHb]
    by_cases h : l i = 0
    · simp [h]
    · simp [h]
  have hcoef : ∀ j, inner ℂ (b j) (x - z) = if l j = 0 then 0 else inner ℂ (b j) x := fun j => by
    have h1 : inner ℂ (b j) z = if l j = 0 then inner ℂ (b j) x else 0 := by
      rw [hz, b.orthonormal.inner_right_fintype]
    rw [inner_sub_right, h1]
    split_ifs <;> simp
  have hnorm : ‖x - z‖ ^ 2 = ∑ i, if l i = 0 then 0 else ‖inner ℂ (b i) x‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (x - z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoef]
    split_ifs <;> simp
  have hquad : (inner ℂ x (H x)).re = ∑ i, l i * ‖inner ℂ (b i) x‖ ^ 2 := by
    rw [← b.sum_inner_mul_inner x (H x), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : inner ℂ (b i) (H x) = ((l i : ℝ) : ℂ) * inner ℂ (b i) x := by
      rw [← hH, hHb, inner_smul_left, Complex.conj_ofReal]
    rw [h1, ← inner_conj_symm x (b i), mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hFx : x - F x = (x - z) - F (x - z) := by
    rw [map_sub, hker z hHz]
    abel
  have h1 : (inner ℂ x (x - F x)).re ≤ ‖x - z‖ ^ 2 := by
    rw [symProj_re_inner_sub hF, hFx]
    exact pow_le_pow_left₀ (norm_nonneg _) (symProj_norm_sub_le hF _) 2
  refine (mul_le_mul_of_nonneg_left h1 hc).trans ?_
  rw [hnorm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases eq_or_ne (l i) 0 with h | h
  · simp [h]
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonneg_right ((hev i).resolve_left h) (sq_nonneg _)

/-- If `H ≥ 0`, `H² ≥ c H` and the symmetric projection `F` fixes the kernel of `H`, then `H ≥ c (1 − F)`. -/
theorem gap_of_sq_ge {H F : V →ₗ[ℂ] V} (hH : H.IsPositive) (hF : F.IsSymmetricProjection)
    (hker : ∀ x, H x = 0 → F x = x) {c : ℝ}
    (hsq : ∀ x, c * (inner ℂ x (H x)).re ≤ ‖H x‖ ^ 2) (x : V) :
    c * (inner ℂ x (x - F x)).re ≤ (inner ℂ x (H x)).re := by
  have hpos : 0 ≤ (inner ℂ x (H x)).re := hH.re_inner_nonneg_right x
  rcases le_total c 0 with hc | hc
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg hc ?_) hpos
    rw [symProj_re_inner_sub hF]
    positivity
  · refine gap_of_eigenvalues_ge hH.isSymmetric hF hker hc (fun i => ?_) x
    have h0 : 0 ≤ hH.isSymmetric.eigenvalues rfl i := hH.nonneg_eigenvalues rfl i
    have h1 := hsq (hH.isSymmetric.eigenvectorBasis rfl i)
    have hb1 : ‖hH.isSymmetric.eigenvectorBasis rfl i‖ = 1 := (hH.isSymmetric.eigenvectorBasis rfl).orthonormal.1 i
    rw [hH.isSymmetric.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_smul, hb1] at h1
    generalize hH.isSymmetric.eigenvalues rfl i = l at h0 h1 ⊢
    have h2 : c * l ≤ l ^ 2 := by simpa using h1
    rcases h0.eq_or_lt with h | h
    · exact Or.inl h.symm
    · refine Or.inr (le_of_mul_le_mul_right ?_ h)
      rw [← sq]
      exact h2

end FiniteDim

/-! ### Sums of complements -/

/-- The operator `Σᵢ (1 − Pᵢ)`. -/
def complSum {κ : Type*} [Fintype κ] (P : κ → V →ₗ[ℂ] V) : V →ₗ[ℂ] V := ∑ i, (LinearMap.id - P i)

theorem complSum_apply {κ : Type*} [Fintype κ] (P : κ → V →ₗ[ℂ] V) (x : V) :
    complSum P x = ∑ i, (x - P i x) := by
  simp [complSum, LinearMap.sum_apply]

theorem re_inner_complSum {κ : Type*} [Fintype κ] (P : κ → V →ₗ[ℂ] V) (x : V) :
    (inner ℂ x (complSum P x)).re = ∑ i, (inner ℂ x (x - P i x)).re := by
  rw [complSum_apply, inner_sum, Complex.re_sum]

theorem complSum_isPositive {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) : (complSum P).IsPositive := by
  have hs : (complSum P).IsSymmetric :=
    LinearMap.isSymmetric_sum _ fun i _ => LinearMap.IsSymmetric.id.sub (hP i).isSymmetric
  refine ⟨hs, fun x => ?_⟩
  rw [hs]
  change 0 ≤ (inner ℂ x (complSum P x)).re
  rw [re_inner_complSum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [symProj_re_inner_sub (hP i)]
  positivity

/-- A vector in the kernel of `Σᵢ (1 − Pᵢ)` is fixed by every `Pᵢ`. -/
theorem fixed_of_complSum_eq_zero {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) {x : V} (hx : complSum P x = 0) (i : κ) : P i x = x := by
  have h1 := re_inner_complSum P x
  rw [hx, inner_zero_right, Complex.zero_re] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [symProj_re_inner_sub (hP i)]; positivity).1 h1.symm i (Finset.mem_univ i)
  rw [symProj_re_inner_sub (hP i)] at h2
  have h3 : x - P i x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  exact (sub_eq_zero.1 h3).symm

/-! ### The path of length `N` -/

/-- The largest eigenvalue of the adjacency matrix of a path with `N` vertices is `2 cos (π / (N + 1))`:
`Σ_{i + 1 = j} aᵢ aⱼ ≤ cos (π / (N + 1)) Σᵢ aᵢ²`. -/
theorem sum_neighbour_mul_le_cos {N : ℕ} (a : Fin N → ℝ) :
    ∑ i, ∑ j, (if i.1 + 1 = j.1 then a i * a j else 0) ≤ Real.cos (Real.pi / (N + 1)) * ∑ i, a i ^ 2 := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  set θ : ℝ := Real.pi / (N + 1) with hθ
  have hθN : ((N : ℝ) + 1) * θ = Real.pi := by rw [hθ]; field_simp
  have hθ0 : 0 < θ := by positivity
  -- the positive eigenvector `s i = sin ((i + 1) θ)`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, ∀ m, σ m = Real.sin (m * θ) := ⟨_, fun _ => rfl⟩
  have hpos : ∀ i : Fin N, 0 < σ (i.1 + 1) := fun i => by
    rw [hσ]
    have h1 : ((i.1 + 1 : ℕ) : ℝ) < N + 1 := by exact_mod_cast Nat.succ_lt_succ i.2
    have h2 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hθN]; exact mul_lt_mul_of_pos_right h1 hθ0)
  have hrec : ∀ m : ℕ, σ (m + 2) + σ m = 2 * Real.cos θ * σ (m + 1) := fun m => by
    have e1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [hσ, hσ, hσ, e1, e2, Real.sin_add, Real.sin_sub]
    ring
  have hup : ∀ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then σ (j.1 + 1) else 0) = σ (i.1 + 2) := fun i => by
    by_cases h : i.1 + 1 < N
    · rw [Finset.sum_eq_single (⟨i.1 + 1, h⟩ : Fin N)]
      · simp
      · intro j _ hj
        exact ite_eq_right fun e => hj (Fin.ext e.symm)
      · simp
    · have e : i.1 + 2 = N + 1 := by have := i.2; omega
      rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by have := j.2; omega), e, hσ]
      push_cast
      rw [hθN, Real.sin_pi]
  have hdown : ∀ j : Fin N, ∑ i : Fin N, (if i.1 + 1 = j.1 then σ (i.1 + 1) else 0) = σ j.1 := fun j => by
    rcases Nat.eq_zero_or_pos j.1 with h | h
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right (by omega), h, hσ]
      simp
    · have hj : j.1 - 1 < N := by have := j.2; omega
      have e : j.1 - 1 + 1 = j.1 := by omega
      rw [Finset.sum_eq_single (⟨j.1 - 1, hj⟩ : Fin N)]
      · simp [e]
      · intro i _ hi
        exact ite_eq_right fun e' => hi (Fin.ext (by simp only; omega))
      · simp
  have hterm : ∀ i j : Fin N, (if i.1 + 1 = j.1 then a i * a j else 0) ≤
      a i ^ 2 / (2 * σ (i.1 + 1)) * (if i.1 + 1 = j.1 then σ (j.1 + 1) else 0) +
        a j ^ 2 / (2 * σ (j.1 + 1)) * (if i.1 + 1 = j.1 then σ (i.1 + 1) else 0) := fun i j => by
    split_ifs
    · have hi := hpos i
      have hj := hpos j
      generalize σ (i.1 + 1) = u at hi ⊢
      generalize σ (j.1 + 1) = v at hj ⊢
      have e : a i ^ 2 / (2 * u) * v + a j ^ 2 / (2 * v) * u - a i * a j =
          (a i * v - a j * u) ^ 2 / (2 * u * v) := by
        field_simp
        ring
      have h0 : 0 ≤ (a i * v - a j * u) ^ 2 / (2 * u * v) := by positivity
      linarith only [e, h0]
    · simp
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin N =>
    a j ^ 2 / (2 * σ (j.1 + 1)) * (if i.1 + 1 = j.1 then σ (i.1 + 1) else 0))]
  simp only [← Finset.mul_sum, hup, hdown]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := (hpos i).ne'
  rw [← mul_add, hrec]
  field_simp

end Projections

end Rqc

end
