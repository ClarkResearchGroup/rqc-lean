import RqcLean.Entropy.GapFactor
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral gaps of sums of projections

Gaps `Δ ⟨x, x − F x⟩ ≤ Σᵢ ⟨x, x − Pᵢ x⟩` for orthogonal projections `Pᵢ` on a finite-dimensional complex inner
product space whose common fixed vectors are fixed by the projection `F`, and the same statements for conditional
expectations on matrices with the Hilbert–Schmidt pairing `hsRe`.

## Main results

* `gap_of_sq_ge`: `H ≥ 0` with `H² ≥ c H` and `ker H ⊆ ran F` satisfies `H ≥ c (1 − F)`.
* `two_projection_anticomm`: `‖P' P − G‖ ≤ η` for a projection `G` below `P` and `P'` implies
  `{1 − P, 1 − P'} ≥ −η ((1 − P) + (1 − P'))`.
* `symProj_gap_chain`, `hsGap_chain`: a chain of projections in which non-neighbours commute and neighbours satisfy
  the overlap bound with `η` has gap at least `1 − 2 η`.
* `exists_symProj_gap`, `exists_hsGap`: a finite family of projections has some positive gap.
-/

noncomputable section

namespace Rqc

open Matrix

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `P (P x) = P x` for a symmetric projection. -/
theorem symProj_idem {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) : P (P x) = P x :=
  LinearMap.congr_fun hP.isIdempotentElem x

/-- `re ⟨x, x − P x⟩ = ‖x − P x‖²` for a symmetric projection. -/
theorem symProj_re_inner_sub {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) :
    (inner ℂ x (x - P x)).re = ‖x - P x‖ ^ 2 := by
  have h0 : inner ℂ (P x) (x - P x) = 0 := by
    rw [hP.isSymmetric, map_sub, symProj_idem hP, sub_self, inner_zero_right]
  have h1 : inner ℂ (x - P x) (x - P x) = inner ℂ x (x - P x) := by
    rw [inner_sub_left, h0, sub_zero]
  rw [← h1]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (x - P x)

/-- `re ⟨x, P x⟩ = ‖P x‖²` for a symmetric projection. -/
theorem symProj_re_inner {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) :
    (inner ℂ x (P x)).re = ‖P x‖ ^ 2 := by
  have h1 : inner ℂ (P x) (P x) = inner ℂ x (P x) := by
    rw [hP.isSymmetric, symProj_idem hP]
  rw [← h1]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P x)

/-- The complement of a symmetric projection is a contraction. -/
theorem symProj_norm_sub_le {P : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection) (x : V) : ‖x - P x‖ ≤ ‖x‖ := by
  have h1 := symProj_re_inner_sub hP x
  have h2 : (inner ℂ x (x - P x)).re ≤ ‖x‖ * ‖x - P x‖ := re_inner_le_norm (𝕜 := ℂ) x (x - P x)
  by_contra h
  push Not at h
  have h3 := norm_nonneg x
  nlinarith [mul_pos (lt_of_le_of_lt h3 h) (sub_pos.2 h)]

/-- Complements of commuting projections have a nonnegative product. -/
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

/-- **Two projections.** If `G` is a projection with `P G = G`, `P' G = G` and `‖P' P − G‖ ≤ η`, then
`2 re ⟨(1 − P) x, (1 − P') x⟩ ≥ −η (⟨x, (1 − P) x⟩ + ⟨x, (1 − P') x⟩)`. -/
theorem two_projection_anticomm {P P' G : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hP' : P'.IsSymmetricProjection) (hG : G.IsSymmetricProjection) (hPG : ∀ x, P (G x) = G x)
    (hP'G : ∀ x, P' (G x) = G x) {η : ℝ} (hη : 0 ≤ η) (h : ∀ x, ‖P' (P x) - G x‖ ≤ η * ‖x‖) (x : V) :
    -η * ((inner ℂ x (x - P x)).re + (inner ℂ x (x - P' x)).re) ≤
      2 * (inner ℂ (x - P x) (x - P' x)).re := by
  -- `G P = G`
  have hGP : ∀ z, G (P z) = G z := fun z => by
    refine ext_inner_left ℂ fun w => ?_
    rw [← hG.isSymmetric, ← hP.isSymmetric, hPG, hG.isSymmetric]
  obtain ⟨y, hy⟩ : ∃ y, y = x - G x := ⟨_, rfl⟩
  have hGy : G y = 0 := by rw [hy, map_sub, symProj_idem hG, sub_self]
  have e1 : x - P x = y - P y := by rw [hy, map_sub, hPG]; abel
  have e2 : x - P' x = y - P' y := by rw [hy, map_sub, hP'G]; abel
  rw [symProj_re_inner_sub hP, symProj_re_inner_sub hP', e1, e2, ← symProj_re_inner_sub hP,
    ← symProj_re_inner_sub hP']
  obtain ⟨a, ha⟩ : ∃ a, a = P y := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = P' y := ⟨_, rfl⟩
  have hya : (inner ℂ y a).re = ‖a‖ ^ 2 := by rw [ha]; exact symProj_re_inner hP y
  have hyb : (inner ℂ y b).re = ‖b‖ ^ 2 := by rw [hb]; exact symProj_re_inner hP' y
  have hay : (inner ℂ a y).re = ‖a‖ ^ 2 := by rw [← hya]; exact inner_re_symm (𝕜 := ℂ) a y
  have hyy : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  -- the overlap bound
  have hab : (inner ℂ a b).re ≤ η * (‖a‖ * ‖b‖) := by
    have h1 : inner ℂ a b = inner ℂ (P' (P a) - G a) b := by
      have hPa : P a = a := by rw [ha, symProj_idem hP]
      have hGa : G a = 0 := by rw [ha, hGP, hGy]
      have hPb : P' b = b := by rw [hb, symProj_idem hP']
      rw [hGa, sub_zero, hPa, hP'.isSymmetric, hPb]
    rw [h1]
    calc (inner ℂ (P' (P a) - G a) b).re ≤ ‖P' (P a) - G a‖ * ‖b‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ η * ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_right (h a) (norm_nonneg b)
      _ = η * (‖a‖ * ‖b‖) := by ring
  -- Cauchy–Schwarz for `y` and `a + b`
  have hsum : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (inner ℂ a b).re + ‖b‖ ^ 2 := norm_add_sq (𝕜 := ℂ) a b
  have hCS : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖y‖ * ‖a + b‖ := by
    have h1 : (inner ℂ y (a + b)).re ≤ ‖y‖ * ‖a + b‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    rw [inner_add_right, Complex.add_re, hya, hyb] at h1
    exact h1
  have hA : ‖a‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := symProj_re_inner_sub hP y
    rw [inner_sub_right, Complex.sub_re, hyy, ← ha, hya] at h1
    nlinarith [sq_nonneg ‖y - a‖]
  have hB : ‖b‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 := symProj_re_inner_sub hP' y
    rw [inner_sub_right, Complex.sub_re, hyy, ← hb, hyb] at h1
    nlinarith [sq_nonneg ‖y - b‖]
  rw [← ha, ← hb]
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re, hya, hyb, hay, hyy]
  -- real arithmetic
  generalize (inner ℂ a b).re = c at *
  obtain ⟨s, hs⟩ : ∃ s, s = ‖a‖ ^ 2 + ‖b‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖y‖ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hs2 : s ≤ 2 * M := by rw [hs, hM]; linarith
  have h2c : 2 * c ≤ η * s := by
    rw [hs]
    nlinarith [mul_nonneg hη (sq_nonneg (‖a‖ - ‖b‖))]
  have hsq : s ^ 2 ≤ M * (s + 2 * c) := by
    have h1 : s ^ 2 ≤ (‖y‖ * ‖a + b‖) ^ 2 := pow_le_pow_left₀ hs0 (hs ▸ hCS) 2
    rw [mul_pow, hsum, ← hM] at h1
    rw [hs] at h1 ⊢
    linarith
  suffices hgoal : 0 ≤ 2 * M - 2 * s + 2 * c + η * (2 * M - s) by
    rw [← hM]
    rw [hs] at hgoal
    linarith
  rcases hM0.eq_or_lt with h0 | hpos
  · have hs00 : s = 0 := by linarith
    have hae : ‖a‖ = 0 := by
      have : ‖a‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hbe : ‖b‖ = 0 := by
      have : ‖b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hc : 0 ≤ 2 * c := by
      have := sq_nonneg ‖a + b‖
      rw [hsum, hae, hbe] at this
      linarith
    rw [← h0, hs00]
    linarith
  · have hsM : s ≤ (1 + η) * M := by
      rcases hs0.eq_or_lt with h0 | hspos
      · rw [← h0]; positivity
      · have h1 : s * s ≤ (1 + η) * M * s := by nlinarith [mul_le_mul_of_nonneg_left h2c hM0]
        exact le_of_mul_le_mul_right h1 hspos
    have h1 : 0 ≤ (2 * M - s) * ((1 + η) * M - s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ M * (2 * M - 2 * s + 2 * c + η * (2 * M - s)) := by nlinarith only [h1, hsq]
    exact nonneg_of_mul_nonneg_right h2 hpos

section FiniteDim

variable [FiniteDimensional ℂ V]

/-- **Gap from the eigenvalues.** If every nonzero eigenvalue of the symmetric operator `H` is at least `c ≥ 0`, all
eigenvalues are nonnegative and `ker H ⊆ ran F`, then `H ≥ c (1 − F)`. -/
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

/-- **Gap from `H² ≥ c H`** for `H ≥ 0` with `ker H ⊆ ran F`. -/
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

/-- `Σᵢ (1 − Pᵢ)`. -/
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

/-- The kernel of `Σᵢ (1 − Pᵢ)` consists of the common fixed vectors. -/
theorem fixed_of_complSum_eq_zero {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) {x : V} (hx : complSum P x = 0) (i : κ) : P i x = x := by
  have h1 := re_inner_complSum P x
  rw [hx, inner_zero_right, Complex.zero_re] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [symProj_re_inner_sub (hP i)]; positivity).1 h1.symm i (Finset.mem_univ i)
  rw [symProj_re_inner_sub (hP i)] at h2
  have h3 : x - P i x = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  exact (sub_eq_zero.1 h3).symm

/-- Along a chain, `Σ_{i, j : i + 1 = j} (dᵢ + dⱼ) ≤ 2 Σᵢ dᵢ` for `d ≥ 0`. -/
theorem sum_neighbour_le {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then d i + d j else 0) ≤ 2 * ∑ i, d i := by
  have h1 : ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then d i else 0) ≤ ∑ i, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun j : Fin N => i.1 + 1 = j.1).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
        rw [← (Finset.mem_filter.1 ha).2, ← (Finset.mem_filter.1 hb).2])
    exact mul_le_of_le_one_left (hd i) (by exact_mod_cast hc)
  have h2 : ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then d j else 0) ≤ ∑ j, d j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun i : Fin N => i.1 + 1 = j.1).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
        have h3 := (Finset.mem_filter.1 ha).2
        have h4 := (Finset.mem_filter.1 hb).2
        omega)
    exact mul_le_of_le_one_left (hd j) (by exact_mod_cast hc)
  have h3 : ∀ i j : Fin N, (if i.1 + 1 = j.1 then d i + d j else 0) =
      (if i.1 + 1 = j.1 then d i else 0) + (if i.1 + 1 = j.1 then d j else 0) := fun i j => by
    split_ifs <;> simp
  simp only [h3, Finset.sum_add_distrib]
  linarith

variable [FiniteDimensional ℂ V]

/-- **Gap of a chain of projections.** Projections `P₀, …, P_{N−1}` in which non-neighbours commute, and neighbours
satisfy `‖P_{i+1} Pᵢ − G‖ ≤ η` for a projection `G` below both, satisfy `Σᵢ (1 − Pᵢ) ≥ (1 − 2 η) (1 − F)` for every
projection `F` that fixes the common fixed vectors. -/
theorem symProj_gap_chain {N : ℕ} {P : Fin N → V →ₗ[ℂ] V} {F : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hker : ∀ x, (∀ i, P i x = x) → F x = x)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ x, P i (P j x) = P j (P i x)) {η : ℝ} (hη : 0 ≤ η)
    (hover : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : V →ₗ[ℂ] V, G.IsSymmetricProjection ∧
      (∀ x, P i (G x) = G x) ∧ (∀ x, P j (G x) = G x) ∧ ∀ x, ‖P j (P i x) - G x‖ ≤ η * ‖x‖) (x : V) :
    (1 - 2 * η) * (inner ℂ x (x - F x)).re ≤ ∑ i, (inner ℂ x (x - P i x)).re := by
  rw [← re_inner_complSum]
  refine gap_of_sq_ge (complSum_isPositive hP) hF
    (fun z hz => hker z fun i => fixed_of_complSum_eq_zero hP hz i) (fun z => ?_) x
  obtain ⟨d, hd⟩ : ∃ d : Fin N → ℝ, d = fun i => (inner ℂ z (z - P i z)).re := ⟨_, rfl⟩
  have hdi : ∀ i, (inner ℂ z (z - P i z)).re = d i := fun i => by rw [hd]
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    rw [← hdi, symProj_re_inner_sub (hP i)]; positivity
  -- one pair
  have hadj : ∀ i j : Fin N, i.1 + 1 = j.1 →
      -(η / 2) * (d i + d j) ≤ (inner ℂ (z - P i z) (z - P j z)).re := fun i j hij => by
    obtain ⟨G, hG, h1, h2, h3⟩ := hover i j hij
    have h4 := two_projection_anticomm (hP i) (hP j) hG h1 h2 hη h3 z
    rw [hdi, hdi] at h4
    linarith
  have hsymm : ∀ i j : Fin N, (inner ℂ (z - P i z) (z - P j z)).re = (inner ℂ (z - P j z) (z - P i z)).re :=
    fun i j => inner_re_symm (𝕜 := ℂ) _ _
  have hpair : ∀ i j : Fin N, (if i = j then d i else 0) - η / 2 * (if i.1 + 1 = j.1 then d i + d j else 0)
      - η / 2 * (if j.1 + 1 = i.1 then d j + d i else 0) ≤ (inner ℂ (z - P i z) (z - P j z)).re := fun i j => by
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [ite_eq_right hne, ite_eq_right (show ¬ j.1 + 1 = i.1 by omega)]
      by_cases h1 : i.1 + 1 = j.1
      · rw [ite_eq_left h1]
        linarith [hadj i j h1]
      · rw [ite_eq_right h1]
        have := symProj_inner_sub_nonneg_of_comm (hP i) (hP j) (hcomm i j (by omega)) z
        linarith
    · have he : i = j := Fin.ext h
      subst he
      rw [ite_eq_left rfl, ite_eq_right (show ¬ i.1 + 1 = i.1 by omega), ← hdi, symProj_re_inner_sub (hP i)]
      have : (inner ℂ (z - P i z) (z - P i z)).re = ‖z - P i z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [this]
      linarith
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      rw [ite_eq_right hne, ite_eq_right (show ¬ i.1 + 1 = j.1 by omega), hsymm]
      by_cases h1 : j.1 + 1 = i.1
      · rw [ite_eq_left h1]
        linarith [hadj j i h1]
      · rw [ite_eq_right h1]
        have := symProj_inner_sub_nonneg_of_comm (hP j) (hP i) (hcomm j i (by omega)) z
        linarith
  have hexp : ‖complSum P z‖ ^ 2 = ∑ i, ∑ j, (inner ℂ (z - P i z) (z - P j z)).re := by
    have h1 : ‖complSum P z‖ ^ 2 = (inner ℂ (complSum P z) (complSum P z)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [h1, complSum_apply, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Complex.re_sum]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
  rw [Finset.sum_comm (f := fun i j : Fin N => if j.1 + 1 = i.1 then d j + d i else 0)] at hsum
  have hn := mul_le_mul_of_nonneg_left (sum_neighbour_le hd0) (div_nonneg hη zero_le_two)
  rw [hexp, re_inner_complSum]
  simp only [hdi]
  linarith

/-- **Some positive gap.** Finitely many projections whose common fixed vectors are fixed by the projection `F` satisfy
`Σᵢ (1 − Pᵢ) ≥ Δ (1 − F)` for some `Δ > 0`. -/
theorem exists_symProj_gap {κ : Type*} [Fintype κ] {P : κ → V →ₗ[ℂ] V} {F : V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection) (hF : F.IsSymmetricProjection)
    (hker : ∀ x, (∀ i, P i x = x) → F x = x) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ x, Δ * (inner ℂ x (x - F x)).re ≤ ∑ i, (inner ℂ x (x - P i x)).re := by
  classical
  have hH := complSum_isPositive hP
  obtain ⟨l, hl⟩ : ∃ l, l = hH.isSymmetric.eigenvalues rfl := ⟨_, rfl⟩
  have hl0 : ∀ i, 0 ≤ l i := fun i => by rw [hl]; exact hH.nonneg_eigenvalues rfl i
  -- the least nonzero eigenvalue, or `1`
  obtain ⟨Δ, hΔ, hle⟩ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ i, l i = 0 ∨ Δ ≤ l i := by
    let s : Finset ℝ := insert 1 ((Finset.univ.image l).filter fun t => t ≠ 0)
    have hs : s.Nonempty := Finset.insert_nonempty _ _
    refine ⟨s.min' hs, ?_, fun i => ?_⟩
    · have hm := s.min'_mem hs
      rcases Finset.mem_insert.1 hm with h | h
      · rw [h]; exact one_pos
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h1
        exact lt_of_le_of_ne (hi ▸ hl0 i) (Ne.symm h2)
    · by_cases h : l i = 0
      · exact Or.inl h
      · exact Or.inr (s.min'_le _ (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem l (Finset.mem_univ i), h⟩)))
  refine ⟨Δ, hΔ, fun x => ?_⟩
  rw [← re_inner_complSum]
  exact gap_of_eigenvalues_ge hH.isSymmetric hF
    (fun z hz => hker z fun i => fixed_of_complSum_eq_zero hP hz i) hΔ.le (fun i => by rw [← hl]; exact hle i) x

end Projections

/-! ## Conditional expectations with the Hilbert–Schmidt pairing -/

section HSGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

omit [DecidableEq ι] in
/-- Matrices as vectors of `EuclideanSpace ℂ (ι × ι)`. -/
def hsVec : Mat ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (LinearEquiv.curry ℂ ℂ ι ι).symm.trans (WithLp.linearEquiv 2 ℂ (ι × ι → ℂ)).symm

omit [DecidableEq ι] in
theorem inner_hsVec (X Y : Mat) : inner ℂ (hsVec X) (hsVec Y) = (Xᴴ * Y).trace := by
  rw [trace_conjTranspose_mul_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact mul_comm _ _

omit [DecidableEq ι] in
theorem re_inner_hsVec (X Y : Mat) : (inner ℂ (hsVec X) (hsVec Y)).re = hsRe X Y := by
  rw [inner_hsVec, hsRe]

omit [DecidableEq ι] in
theorem norm_sq_hsVec (X : Mat) : ‖hsVec X‖ ^ 2 = hsRe X X := by
  rw [← re_inner_hsVec]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

omit [DecidableEq ι] in
/-- A linear map on matrices as an operator on `EuclideanSpace ℂ (ι × ι)`. -/
def hsOp (E : Mat →ₗ[ℂ] Mat) : EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  hsVec.toLinearMap ∘ₗ E ∘ₗ hsVec.symm.toLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem hsOp_hsVec (E : Mat →ₗ[ℂ] Mat) (X : Mat) : hsOp E (hsVec X) = hsVec (E X) := by
  simp [hsOp]

theorem IsCondExp.isSymmetricProjection_hsOp {E : Mat →ₗ[ℂ] Mat} (hE : IsCondExp E) :
    (hsOp E).IsSymmetricProjection := by
  refine ⟨LinearMap.ext fun x => ?_, fun x y => ?_⟩
  · obtain ⟨X, rfl⟩ := hsVec.surjective x
    rw [Module.End.mul_apply, hsOp_hsVec, hsOp_hsVec, hE.idem]
  · obtain ⟨X, rfl⟩ := hsVec.surjective x
    obtain ⟨Y, rfl⟩ := hsVec.surjective y
    rw [hsOp_hsVec, hsOp_hsVec, inner_hsVec, inner_hsVec, ← hE.map_conjTranspose, hE.trace_mul]

omit [DecidableEq ι] in
theorem re_inner_hsVec_sub_hsOp (E : Mat →ₗ[ℂ] Mat) (X : Mat) :
    (inner ℂ (hsVec X) (hsVec X - hsOp E (hsVec X))).re = hsRe X (X - E X) := by
  rw [hsOp_hsVec, ← map_sub, re_inner_hsVec]

/-- **Gap of a chain of conditional expectations.** Conditional expectations `E₀, …, E_{N−1}` in which non-neighbours
commute, and neighbours satisfy `‖(E_{i+1} Eᵢ − G) X‖_HS ≤ η ‖X‖_HS` for a conditional expectation `G` below both,
satisfy `(1 − 2 η) ⟨X, X − F X⟩ ≤ Σᵢ ⟨X, X − Eᵢ X⟩`, if `F` fixes every common fixed point. -/
theorem hsGap_chain {N : ℕ} {E : Fin N → Mat →ₗ[ℂ] Mat} {F : Mat →ₗ[ℂ] Mat} (hE : ∀ i, IsCondExp (E i))
    (hF : IsCondExp F) (hker : ∀ X, (∀ i, E i X = X) → F X = X)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ X, E i (E j X) = E j (E i X)) {η : ℝ} (hη : 0 ≤ η)
    (hover : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : Mat →ₗ[ℂ] Mat, IsCondExp G ∧ (∀ X, E i (G X) = G X) ∧
      (∀ X, E j (G X) = G X) ∧
      ∀ X, hsRe (E j (E i X) - G X) (E j (E i X) - G X) ≤ η ^ 2 * hsRe X X) (X : Mat) :
    (1 - 2 * η) * hsRe X (X - F X) ≤ ∑ i, hsRe X (X - E i X) := by
  have h := symProj_gap_chain (P := fun i => hsOp (E i)) (F := hsOp F)
    (fun i => (hE i).isSymmetricProjection_hsOp) hF.isSymmetricProjection_hsOp ?_ ?_ hη ?_ (hsVec X)
  · simpa only [re_inner_hsVec_sub_hsOp] using h
  · intro x hx
    obtain ⟨Y, rfl⟩ := hsVec.surjective x
    rw [hsOp_hsVec, hker Y fun i => hsVec.injective (by rw [← hsOp_hsVec]; exact hx i)]
  · intro i j hij x
    obtain ⟨Y, rfl⟩ := hsVec.surjective x
    simp only [hsOp_hsVec, hcomm i j hij]
  · intro i j hij
    obtain ⟨G, hG, h1, h2, h3⟩ := hover i j hij
    refine ⟨hsOp G, hG.isSymmetricProjection_hsOp, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · obtain ⟨Y, rfl⟩ := hsVec.surjective x
      simp only [hsOp_hsVec, h1]
    · obtain ⟨Y, rfl⟩ := hsVec.surjective x
      simp only [hsOp_hsVec, h2]
    · obtain ⟨Y, rfl⟩ := hsVec.surjective x
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη (norm_nonneg _))).1 ?_
      simp only [hsOp_hsVec]
      rw [← map_sub, mul_pow, norm_sq_hsVec, norm_sq_hsVec]
      exact h3 Y

/-- **Some positive gap** for finitely many conditional expectations whose common fixed points are fixed by `F`. -/
theorem exists_hsGap {κ : Type*} [Fintype κ] {E : κ → Mat →ₗ[ℂ] Mat} {F : Mat →ₗ[ℂ] Mat}
    (hE : ∀ i, IsCondExp (E i)) (hF : IsCondExp F) (hker : ∀ X, (∀ i, E i X = X) → F X = X) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ X, Δ * hsRe X (X - F X) ≤ ∑ i, hsRe X (X - E i X) := by
  obtain ⟨Δ, hΔ, h⟩ := exists_symProj_gap (P := fun i => hsOp (E i)) (F := hsOp F)
    (fun i => (hE i).isSymmetricProjection_hsOp) hF.isSymmetricProjection_hsOp (fun x hx => by
      obtain ⟨Y, rfl⟩ := hsVec.surjective x
      rw [hsOp_hsVec, hker Y fun i => hsVec.injective (by rw [← hsOp_hsVec]; exact hx i)])
  refine ⟨Δ, hΔ, fun X => ?_⟩
  simpa only [re_inner_hsVec_sub_hsOp] using h (hsVec X)

end HSGap

end Rqc
