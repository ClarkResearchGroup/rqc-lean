import Mathlib

/-!
# Unit vectors that are nearly eigenvectors of several nearly commuting operators

All operators act on a finite-dimensional complex Hilbert space `H`.

* `exists_near_joint_eigenvector`: let `Y a` be `M` self-adjoint operators of norm at most `1` whose
  commutators have norm at most `ε`, and let `B` be an operator with `‖Y a * B - B * Y a‖ ≤ ε'`.
  For every natural number `J ≥ 1` there are a unit vector `φ` and real numbers `y a ∈ [-1, 1]` such that
  `re ⟪φ, B φ⟫ - ∑ a, ‖Y a φ - y a φ‖ ^ 2` is at least the largest value of `re ⟪ψ, B ψ⟫` over unit
  vectors `ψ`, up to the error `M * (16 / J + J * (ε' + 4 * M * ε))`.
* `exists_near_joint_eigenvector_split`: the same vector nearly maximises `re ⟪ψ, B ψ⟫` and satisfies
  `∑ a, ‖Y a φ - y a φ‖ ^ 2 ≤ M * (16 / J + J * (ε' + 4 * M * ε))`.
* `norm_commutator_sqrt_le`: if `h • 1 ≤ A` with `h > 0`, then
  `‖Y * √A - √A * Y‖ ≤ ‖Y * A - A * Y‖ / (2 * √h)` for every operator `Y`.
* `norm_commutator_cfc_rpow_neg_le` and `norm_commutator_rpow_neg_le`: for `r = (1 / 2) ^ m`,
  `‖Y * A ^ (-r) - A ^ (-r) * Y‖ ≤ r * h ^ (-1 - r) * ‖Y * A - A * Y‖`. The first writes the power as
  `cfc (fun x ↦ x ^ (-r)) A`, the second as `A ^ (-r)`; `rpow_eq_cfc_of_smul_one_le` says that these agree.
  `norm_commutator_cfc_affine_rpow_neg_le` is the version for `(h + b * Q) ^ (-r)` with `Q ≥ 0`.
* `continuous_cfc_of_spectrum_subset`, `continuous_cfc_rpow`, `continuous_cfc_affine_rpow`,
  `continuousOn_cfc_rpow`: continuity of `g ↦ cfc f (Q g)` when `Q` is continuous.
* `cfc_apply_of_eigenvector`: `A v = μ v` gives `cfc f A v = f μ • v`; `cfc_apply_of_eigenvector_of_continuousOn`: the
  same on any Hilbert space, for `f` continuous on the spectrum; `norm_cfc_apply_sub_smul_le`: if `f` is
  Lipschitz with constant `K`, then `‖cfc f A φ - f y φ‖ ≤ K * ‖A φ - y φ‖`.
* `cfc_comp_isometry`: the functional calculus commutes with the inclusion of an invariant subspace.
* `integral_le_smul_one`, `norm_commutator_integral_le`: an average of operators is at most `b • 1` if the averages
  of its quadratic forms are at most `b`, and its commutators are bounded by those of the operators.
-/

namespace Rqc

open Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The Cayley transform of a self-adjoint contraction -/

/-- A real inequality used in `exists_cayley_isometry`. -/
theorem cayley_scalar_ineq {N c s p q : ℝ} (hc : 0 ≤ c) (hs : s ≤ 1) (hp : p ≤ 0) (hq : |q| ≤ N) (hs0 : 0 ≤ s) :
    2 * N + 2 * q ≤ 4 * (2 * N - 2 * (c * p - s * q)) := by
  have hcp : c * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hp
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  rcases le_total 0 q with h | h
  · have : 0 ≤ s * q := mul_nonneg hs0 h
    linarith
  · have : q ≤ s * q := by nlinarith only [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 h)]
    linarith

/-- For a self-adjoint `Y` with `‖Y‖ ≤ 1` the operator `W = (Y - i) (Y + i)⁻¹` preserves norms, its
commutators are at most twice those of `Y`, and for every `w` on the unit circle there is `y ∈ [-1, 1]` with
`‖Y v - y v‖ ≤ 2 ‖W v - w v‖` for all `v`. -/
theorem exists_cayley_isometry [CompleteSpace H] {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y) (hY1 : ‖Y‖ ≤ 1) :
    ∃ W : H →L[ℂ] H, (∀ v, ‖W v‖ = ‖v‖) ∧
      (∀ X : H →L[ℂ] H, ‖X * W - W * X‖ ≤ 2 * ‖Y * X - X * Y‖) ∧
      ∀ w : ℂ, ‖w‖ = 1 → ∃ y : ℝ, |y| ≤ 1 ∧ ∀ v, ‖Y v - (y : ℂ) • v‖ ≤ 2 * ‖W v - w • v‖ := by
  have hsym : ∀ x y : H, ⟪Y x, y⟫_ℂ = ⟪x, Y y⟫_ℂ := fun x y => hY.isSymmetric x y
  have him : ∀ u : H, (⟪Y u, u⟫_ℂ).im = 0 := by
    intro u
    apply Complex.conj_eq_iff_im.1
    rw [inner_conj_symm, hsym]
  have hYn : ∀ v, ‖Y v‖ ≤ ‖v‖ := fun v => by
    simpa using Y.le_of_opNorm_le hY1 v
  -- the inverse of `Y + i`
  have hu : IsUnit (Y + I • (1 : H →L[ℂ] H)) := by
    by_contra hn
    have hmem : -I ∈ spectrum ℂ Y := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro h
      apply hn
      have := h.neg
      convert this using 1
      simp
    have := hY.im_eq_zero_of_mem_spectrum hmem
    simp at this
  obtain ⟨P, hP⟩ := hu
  obtain ⟨R, hQR, hRQ⟩ : ∃ R : H →L[ℂ] H, (Y + I • (1 : H →L[ℂ] H)) * R = 1 ∧
      R * (Y + I • (1 : H →L[ℂ] H)) = 1 := ⟨↑P⁻¹, by rw [← hP]; simp, by rw [← hP]; simp⟩
  have hRu : ∀ u, R (Y u + I • u) = u := fun u => by
    have := congrArg (fun T : H →L[ℂ] H => T u) hRQ
    simpa using this
  have hsurj : ∀ v, ∃ u, v = Y u + I • u := fun v => ⟨R v, by
    have := congrArg (fun T : H →L[ℂ] H => T v) hQR
    simpa using this.symm⟩
  have hplus : ∀ u, ‖Y u + I • u‖ ^ 2 = ‖Y u‖ ^ 2 + ‖u‖ ^ 2 := by
    intro u
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp [him u]
  have hminus : ∀ u, ‖Y u - I • u‖ ^ 2 = ‖Y u‖ ^ 2 + ‖u‖ ^ 2 := by
    intro u
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp [him u]
  have hR1 : ‖R‖ ≤ 1 := by
    refine R.opNorm_le_bound zero_le_one fun v => ?_
    obtain ⟨u, rfl⟩ := hsurj v
    rw [hRu, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hplus]
    exact le_add_of_nonneg_left (sq_nonneg _)
  let W : H →L[ℂ] H := 1 - (2 * I) • R
  have hW : ∀ u, W (Y u + I • u) = Y u - I • u := by
    intro u
    change (Y u + I • u) - (2 * I) • R (Y u + I • u) = _
    rw [hRu]
    module
  have hWn : ∀ v, ‖W v‖ = ‖v‖ := by
    intro v
    obtain ⟨u, rfl⟩ := hsurj v
    rw [hW, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hplus, hminus]
  have hre : ∀ v, (⟪W v, v⟫_ℂ).re ≤ 0 := by
    intro v
    obtain ⟨u, rfl⟩ := hsurj v
    have h1 := norm_add_sq (𝕜 := ℂ) (W (Y u + I • u)) (Y u + I • u)
    have h2 : W (Y u + I • u) + (Y u + I • u) = (2 : ℂ) • Y u := by rw [hW]; module
    rw [h2, hWn, norm_smul, mul_pow, hplus] at h1
    have h3 : ‖Y u‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hYn u) 2
    have h4 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h4] at h1
    simp only [RCLike.re_eq_complex_re] at h1
    linarith only [h1, h3]
  -- the comparison for points in the left half of the circle
  have hleft : ∀ w : ℂ, ‖w‖ = 1 → w.re ≤ 0 →
      ∃ y : ℝ, |y| ≤ 1 ∧ ∀ v, ‖Y v - (y : ℂ) • v‖ ≤ ‖W v - w • v‖ := by
    intro w hw hwr
    have hpos : 0 < 1 - w.re := by linarith
    have hsq : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
    refine ⟨-w.im / (1 - w.re), ?_, fun v => ?_⟩
    · rw [abs_div, abs_neg, abs_of_pos hpos, div_le_one hpos]
      have := Complex.abs_im_le_norm w
      linarith
    obtain ⟨u, rfl⟩ := hsurj v
    set y : ℝ := -w.im / (1 - w.re) with hy
    have hy' : y * (1 - w.re) = -w.im := div_mul_cancel₀ _ hpos.ne'
    have hyi : y * w.im = -(1 + w.re) := by
      have : (y * w.im + (1 + w.re)) * (1 - w.re) = 0 := by linear_combination w.im * hy' - hsq
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hpos.ne'
    have hc : (1 - w) * (y : ℂ) = I * (1 + w) := by
      apply Complex.ext
      · simp only [mul_re, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, I_re, add_re, I_im, add_im]
        linarith only [hy']
      · simp only [mul_im, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, I_re, add_re, I_im, add_im]
        linarith only [hyi]
    set t : H := Y u - (y : ℂ) • u with ht
    have h1 : Y (Y u + I • u) - (y : ℂ) • (Y u + I • u) = Y t + I • t := by
      simp only [ht, map_add, map_sub, map_smul]
      module
    have h2 : W (Y u + I • u) - w • (Y u + I • u) = (1 - w) • t := by
      have : (1 - w) • t = (1 - w) • Y u - ((1 - w) * (y : ℂ)) • u := by rw [ht]; module
      rw [hW, this, hc]
      module
    rw [h1, h2, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hplus, norm_smul, mul_pow]
    have h3 : ‖Y t‖ ^ 2 ≤ ‖t‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hYn t) 2
    have h4 : 2 ≤ ‖1 - w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im]
      linarith only [hsq, hwr]
    linarith only [h3, mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖t‖)]
  refine ⟨W, hWn, fun X => ?_, fun w hw => ?_⟩
  · have h1 : X * W - W * X = (2 * I) • (R * (X * Y - Y * X) * R) := by
      have e1 : R * X - X * R = R * (X * Y - Y * X) * R := by
        calc R * X - X * R = R * X * ((Y + I • (1 : H →L[ℂ] H)) * R)
              - (R * (Y + I • (1 : H →L[ℂ] H))) * X * R := by rw [hQR, hRQ, mul_one, one_mul]
          _ = R * (X * (Y + I • (1 : H →L[ℂ] H)) - (Y + I • (1 : H →L[ℂ] H)) * X) * R := by
              simp only [mul_sub, sub_mul, mul_assoc]
          _ = R * (X * Y - Y * X) * R := by
              congr 2
              simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
              abel
      rw [← e1]
      change X * (1 - (2 * I) • R) - (1 - (2 * I) • R) * X = _
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
      abel
    have h2 : ‖(2 * I : ℂ)‖ = 2 := by simp
    rw [h1, norm_smul, h2, norm_sub_rev (Y * X)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc ‖R * (X * Y - Y * X) * R‖ ≤ ‖R‖ * ‖X * Y - Y * X‖ * ‖R‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X * Y - Y * X‖ * 1 := by gcongr
      _ = ‖X * Y - Y * X‖ := by ring
  · rcases le_total w.re 0 with hwr | hwr
    · obtain ⟨y, hy1, hy⟩ := hleft w hw hwr
      exact ⟨y, hy1, fun v => (hy v).trans (by linarith only [norm_nonneg (W v - w • v)])⟩
    -- expansion of the two distances
    have hexp : ∀ (z : ℂ) (v : H), ‖z‖ = 1 →
        ‖W v - z • v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * (z.re * (⟪W v, v⟫_ℂ).re - z.im * (⟪W v, v⟫_ℂ).im) := by
      intro z v hz
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hWn, norm_smul, hz, one_mul, RCLike.re_eq_complex_re, mul_re]
      ring
    have hmi : ∀ v, |(⟪W v, v⟫_ℂ).im| ≤ ‖v‖ ^ 2 := fun v =>
      (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hWn, sq]))
    have hwi : |w.im| ≤ 1 := hw ▸ Complex.abs_im_le_norm w
    obtain ⟨hw1, hw2⟩ := abs_le.1 hwi
    have hdist : ∃ w' : ℂ, ‖w'‖ = 1 ∧ w'.re ≤ 0 ∧ ∀ v, ‖W v - w' • v‖ ≤ 2 * ‖W v - w • v‖ := by
      rcases le_total 0 w.im with hs | hs
      · refine ⟨I, by simp, by simp, fun v => ?_⟩
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hexp I v (by simp), hexp w v hw]
        have := cayley_scalar_ineq (N := ‖v‖ ^ 2) hwr hw2 (hre v) (hmi v) hs
        simp only [I_re, I_im]
        linarith only [this]
      · refine ⟨-I, by simp, by simp, fun v => ?_⟩
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hexp (-I) v (by simp), hexp w v hw]
        have := cayley_scalar_ineq (N := ‖v‖ ^ 2) (s := -w.im) (q := -(⟪W v, v⟫_ℂ).im) hwr (by linarith) (hre v)
          (by rw [abs_neg]; exact hmi v) (by linarith)
        simp only [neg_re, neg_im, I_re, I_im]
        linarith only [this]
    obtain ⟨w', h1, h2, h3⟩ := hdist
    obtain ⟨y, hy1, hy⟩ := hleft w' h1 h2
    exact ⟨y, hy1, fun v => (hy v).trans (h3 v)⟩

/-! ### Finite Fourier sums -/

/-- Orthogonality of the powers of a primitive `J`-th root of unity. -/
theorem sum_pow_mul_conj_pow {J : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ J) (hn : ‖ζ‖ = 1) {l m : ℕ}
    (hl : l < J) (hm : m < J) :
    ∑ j ∈ range J, (ζ ^ j) ^ l * conj ((ζ ^ j) ^ m) = if l = m then (J : ℂ) else 0 := by
  have hunit : ∀ n : ℕ, ζ ^ n * conj (ζ ^ n) = 1 := fun n => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hn]
    simp
  have hterm : ∀ j : ℕ, (ζ ^ j) ^ l * conj ((ζ ^ j) ^ m) = (ζ ^ l * conj (ζ ^ m)) ^ j := fun j => by
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j l, mul_comm j m]
  simp only [hterm]
  split_ifs with h
  · subst h
    simp only [hunit, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hx : ζ ^ l * conj (ζ ^ m) ≠ 1 := by
      intro hx
      apply h
      apply hζ.pow_inj hl hm
      calc ζ ^ l = ζ ^ l * (ζ ^ m * conj (ζ ^ m)) := by rw [hunit, mul_one]
        _ = (ζ ^ l * conj (ζ ^ m)) * ζ ^ m := by ring
        _ = ζ ^ m := by rw [hx, one_mul]
    have hJ : (ζ ^ l * conj (ζ ^ m)) ^ J = 1 := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm l, mul_comm m, pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [geom_sum_eq hx, hJ, sub_self, zero_div]

/-- Parseval's identity for the finite Fourier sums of vectors `v 0, …, v (J - 1)`, with an operator `X`
inserted. -/
theorem sum_inner_fourier (X : H →L[ℂ] H) (v : ℕ → H) {J : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ J)
    (hn : ‖ζ‖ = 1) :
    ∑ j ∈ range J, ⟪∑ l ∈ range J, conj ((ζ ^ j) ^ l) • v l, X (∑ l ∈ range J, conj ((ζ ^ j) ^ l) • v l)⟫_ℂ
      = J * ∑ l ∈ range J, ⟪v l, X (v l)⟫_ℂ := by
  have h1 : ∀ j : ℕ,
      ⟪∑ l ∈ range J, conj ((ζ ^ j) ^ l) • v l, X (∑ l ∈ range J, conj ((ζ ^ j) ^ l) • v l)⟫_ℂ
        = ∑ l ∈ range J, ∑ m ∈ range J, ((ζ ^ j) ^ l * conj ((ζ ^ j) ^ m)) * ⟪v l, X (v m)⟫_ℂ := by
    intro j
    rw [map_sum, sum_inner]
    refine sum_congr rfl fun l _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_conj]
    ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  simp only [← sum_mul]
  rw [sum_congr rfl fun m hm => by
    rw [sum_pow_mul_conj_pow hζ hn (mem_range.1 hl) (mem_range.1 hm)]]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left hl]

/-- `0 + 1 + … + (n - 1) ≤ n² / 2`. -/
theorem sum_range_cast_le (n : ℕ) : ∑ l ∈ range n, (l : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith only [ih]

/-! ### One operator -/

/-- **One operator.** Let `Y` be self-adjoint with `‖Y‖ ≤ 1`, `X` any operator and `φ` a unit vector. There are
a unit vector `φ'` and `y ∈ [-1, 1]` for which `re ⟪φ', X φ'⟫ - ‖Y φ' - y φ'‖ ^ 2` is at least
`re ⟪φ, X φ⟫ - 16 / J - J * ‖Y * X - X * Y‖`. -/
theorem exists_near_eigenvector_step [CompleteSpace H] {Y : H →L[ℂ] H} (hY : IsSelfAdjoint Y) (hY1 : ‖Y‖ ≤ 1)
    (X : H →L[ℂ] H) {J : ℕ} (hJ : 1 ≤ J) {φ : H} (hφ : ‖φ‖ = 1) :
    ∃ (φ' : H) (y : ℝ), ‖φ'‖ = 1 ∧ |y| ≤ 1 ∧
      (⟪φ, X φ⟫_ℂ).re - (16 / J + J * ‖Y * X - X * Y‖)
        ≤ (⟪φ', X φ'⟫_ℂ).re - ‖Y φ' - (y : ℂ) • φ'‖ ^ 2 := by
  obtain ⟨W, hWn, hWc, hWloc⟩ := exists_cayley_isometry hY hY1
  set δ : ℝ := ‖Y * X - X * Y‖ with hδ
  have hJ0 : J ≠ 0 := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / J) with hζdef
  have hζ : IsPrimitiveRoot ζ J := Complex.isPrimitiveRoot_exp J hJ0
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hJ0
  have hnj : ∀ j : ℕ, ‖ζ ^ j‖ = 1 := fun j => by rw [norm_pow, hn, one_pow]
  choose y hy1 hy using fun j : ℕ => hWloc (ζ ^ j) (hnj j)
  set v : ℕ → H := fun l => (W ^ l) φ with hv
  have hvs : ∀ l, v (l + 1) = W (v l) := fun l => by
    simp only [hv, pow_succ', mul_apply_eq_comp]
  have hv1 : ∀ l, ‖v l‖ = 1 := by
    intro l
    induction l with
    | zero => simpa [hv] using hφ
    | succ l ih => rw [hvs, hWn, ih]
  have hWi : ∀ a b : H, ⟪W a, W b⟫_ℂ = ⟪a, b⟫_ℂ := by
    let L : H →ₗᵢ[ℂ] H := ⟨W.toLinearMap, hWn⟩
    exact fun a b => L.inner_map_map a b
  -- the quadratic form of `X` changes by at most `2 δ` in every step
  have hvX : ∀ l : ℕ, (⟪φ, X φ⟫_ℂ).re - 2 * δ * l ≤ (⟪v l, X (v l)⟫_ℂ).re := by
    intro l
    induction l with
    | zero => simp [hv]
    | succ l ih =>
      have h1 : ⟪v (l + 1), X (v (l + 1))⟫_ℂ
          = ⟪W (v l), (X * W - W * X) (v l)⟫_ℂ + ⟪v l, X (v l)⟫_ℂ := by
        rw [hvs, ← hWi (v l) (X (v l)), ← inner_add_right]
        simp
      have h2 : ‖⟪W (v l), (X * W - W * X) (v l)⟫_ℂ‖ ≤ 2 * δ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hWn, hv1, one_mul]
        have := (X * W - W * X).le_of_opNorm_le (hWc X) (v l)
        rwa [hv1, mul_one] at this
      have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
      rw [h1, add_re, Nat.cast_succ]
      linarith only [ih, h3]
  -- the Fourier sums
  set s : ℕ → H := fun j => ∑ l ∈ range J, conj ((ζ ^ j) ^ l) • v l with hs
  have hsn : ∑ j ∈ range J, ‖s j‖ ^ 2 = (J : ℝ) ^ 2 := by
    have h1 := sum_inner_fourier (1 : H →L[ℂ] H) v hζ hn
    have h2 := congrArg Complex.re h1
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hv1] at h2
    rw [Complex.re_sum] at h2
    have h3 : ∀ j, (((‖s j‖ : ℝ) : ℂ) ^ 2).re = ‖s j‖ ^ 2 := fun j => by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    calc ∑ j ∈ range J, ‖s j‖ ^ 2 = ∑ j ∈ range J, (((‖s j‖ : ℝ) : ℂ) ^ 2).re := by simp only [h3]
      _ = _ := h2
      _ = (J : ℝ) ^ 2 := by
        simp only [Complex.coe_algebraMap, ofReal_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
        rw [← Nat.cast_mul, Complex.natCast_re]
        push_cast
        ring
  have hsX : (J : ℝ) ^ 2 * ((⟪φ, X φ⟫_ℂ).re - J * δ) ≤ ∑ j ∈ range J, (⟪s j, X (s j)⟫_ℂ).re := by
    have h1 := congrArg Complex.re (sum_inner_fourier X v hζ hn)
    rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at h1
    rw [show ∑ j ∈ range J, (⟪s j, X (s j)⟫_ℂ).re = _ from h1]
    have h2 : ∑ l ∈ range J, ((⟪φ, X φ⟫_ℂ).re - 2 * δ * l) ≤ ∑ l ∈ range J, (⟪v l, X (v l)⟫_ℂ).re :=
      sum_le_sum fun l _ => hvX l
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left (sum_range_cast_le J)
      (mul_nonneg zero_le_two (norm_nonneg (Y * X - X * Y)))
    rw [← hδ] at h3
    calc (J : ℝ) ^ 2 * ((⟪φ, X φ⟫_ℂ).re - J * δ)
        = J * (J * (⟪φ, X φ⟫_ℂ).re - 2 * δ * ((J : ℝ) ^ 2 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) hJpos.le
  -- each Fourier sum is close to an eigenvector of `W`
  have hsW : ∀ j, ‖W (s j) - (ζ ^ j) • s j‖ ≤ 2 := by
    intro j
    set w : ℂ := ζ ^ j with hw
    have hww : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnj]
      simp
    have h1 : W (s j) - w • s j = w • ∑ l ∈ range J, (conj (w ^ (l + 1)) • v (l + 1) - conj (w ^ l) • v l) := by
      rw [hs]
      simp only [map_sum, map_smul, smul_sum, ← sum_sub_distrib, ← hw]
      refine sum_congr rfl fun l _ => ?_
      rw [smul_sub, smul_smul w (conj (w ^ (l + 1))), pow_succ, map_mul,
        show w * (conj (w ^ l) * conj w) = conj (w ^ l) * (w * conj w) by ring, hww, mul_one, hvs]
    rw [h1, sum_range_sub (fun l => conj (w ^ l) • v l), norm_smul, hnj, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have hwn : ∀ n : ℕ, ‖w ^ n‖ = 1 := fun n => by rw [norm_pow, hw, hnj, one_pow]
    rw [norm_smul, norm_smul, hv1, hv1, RCLike.norm_conj, RCLike.norm_conj, hwn, hwn]
    norm_num
  have hsY : ∑ j ∈ range J, ‖Y (s j) - (y j : ℂ) • s j‖ ^ 2 ≤ 16 * J := by
    have h1 : ∀ j ∈ range J, ‖Y (s j) - (y j : ℂ) • s j‖ ^ 2 ≤ 16 := fun j _ => by
      have h2 : ‖Y (s j) - (y j : ℂ) • s j‖ ≤ 4 := (hy j (s j)).trans (by linarith only [hsW j])
      calc _ ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = 16 := by norm_num
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  -- one of them is good enough
  set E : ℝ := (⟪φ, X φ⟫_ℂ).re - (16 / J + J * δ) with hE
  have htot : E * ∑ j ∈ range J, ‖s j‖ ^ 2
      ≤ ∑ j ∈ range J, ((⟪s j, X (s j)⟫_ℂ).re - ‖Y (s j) - (y j : ℂ) • s j‖ ^ 2) := by
    rw [hsn, sum_sub_distrib]
    have : E * (J : ℝ) ^ 2 = (J : ℝ) ^ 2 * ((⟪φ, X φ⟫_ℂ).re - J * δ) - 16 * J := by
      rw [hE]
      field_simp
      ring
    linarith only [this, hsX, hsY]
  obtain ⟨j, -, hsj, hgood⟩ : ∃ j ∈ range J, s j ≠ 0 ∧
      E * ‖s j‖ ^ 2 ≤ (⟪s j, X (s j)⟫_ℂ).re - ‖Y (s j) - (y j : ℂ) • s j‖ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hex : ∃ j ∈ range J, s j ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [sum_eq_zero fun j hj => by rw [h0 j hj]; simp] at hsn
      exact (pow_pos hJpos 2).ne hsn
    rw [mul_sum] at htot
    refine absurd htot (not_le.2 (sum_lt_sum (fun j hj => ?_) ?_))
    · by_cases h0 : s j = 0
      · simp [h0]
      · exact (hcon j hj h0).le
    · obtain ⟨j, hj, h0⟩ := hex
      exact ⟨j, hj, hcon j hj h0⟩
  have hspos : 0 < ‖s j‖ := norm_pos_iff.2 hsj
  set c : ℝ := ‖s j‖⁻¹ with hc
  have hc2 : c ^ 2 * ‖s j‖ ^ 2 = 1 := by rw [← mul_pow, hc, inv_mul_cancel₀ hspos.ne', one_pow]
  have hcn : ‖(c : ℂ)‖ = c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hspos.le)]
  refine ⟨(c : ℂ) • s j, y j, ?_, hy1 j, ?_⟩
  · rw [norm_smul, hcn, hc, inv_mul_cancel₀ hspos.ne']
  · have h1 : (⟪(c : ℂ) • s j, X ((c : ℂ) • s j)⟫_ℂ).re = c ^ 2 * (⟪s j, X (s j)⟫_ℂ).re := by
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, sq]
    have h2 : ‖Y ((c : ℂ) • s j) - (y j : ℂ) • (c : ℂ) • s j‖ ^ 2
        = c ^ 2 * ‖Y (s j) - (y j : ℂ) • s j‖ ^ 2 := by
      rw [map_smul, smul_comm, ← smul_sub, norm_smul, hcn, mul_pow]
    rw [h1, h2, ← mul_sub]
    calc E = c ^ 2 * (E * ‖s j‖ ^ 2) := by linear_combination -E * hc2
      _ ≤ _ := mul_le_mul_of_nonneg_left hgood (sq_nonneg c)

/-! ### Several operators -/

/-- On a nonzero finite-dimensional space `re ⟪ψ, B ψ⟫` attains its maximum over the unit vectors. -/
theorem exists_unit_max_re_inner [FiniteDimensional ℂ H] [Nontrivial H] (B : H →L[ℂ] H) :
    ∃ φ : H, ‖φ‖ = 1 ∧ ∀ ψ : H, ‖ψ‖ = 1 → (⟪ψ, B ψ⟫_ℂ).re ≤ (⟪φ, B φ⟫_ℂ).re := by
  have : ProperSpace H := FiniteDimensional.proper_rclike ℂ H
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hne : (Metric.sphere (0 : H) 1).Nonempty :=
    ⟨((‖x‖ : ℂ)⁻¹) • x, by simpa using norm_smul_inv_norm (𝕜 := ℂ) hx⟩
  obtain ⟨φ, hφ, hmax⟩ := (isCompact_sphere (0 : H) 1).exists_isMaxOn hne
    (f := fun ψ => (⟪ψ, B ψ⟫_ℂ).re) (by fun_prop)
  exact ⟨φ, by simpa using hφ, fun ψ hψ => hmax (by simpa using hψ)⟩

/-- **A nearly joint eigenvector.** Let `Y a`, `a ∈ ι`, be self-adjoint operators with `‖Y a‖ ≤ 1` and
`‖Y a * Y b - Y b * Y a‖ ≤ ε`, let `B` be an operator with `‖Y a * B - B * Y a‖ ≤ ε'`, and let `J ≥ 1`. Write
`M` for the number of elements of `ι`. There are a unit vector `φ` and `y a ∈ [-1, 1]` such that, for every
unit vector `ψ`, `re ⟪φ, B φ⟫ - ∑ a, ‖Y a φ - y a φ‖ ^ 2` is at least
`re ⟪ψ, B ψ⟫ - M * (16 / J + J * (ε' + 4 * M * ε))`. -/
theorem exists_near_joint_eigenvector [FiniteDimensional ℂ H] [CompleteSpace H] [Nontrivial H]
    {ι : Type*} [Fintype ι] {Y : ι → H →L[ℂ] H} (hY : ∀ a, IsSelfAdjoint (Y a)) (hY1 : ∀ a, ‖Y a‖ ≤ 1)
    {ε ε' : ℝ} (hYY : ∀ a b, ‖Y a * Y b - Y b * Y a‖ ≤ ε)
    {B : H →L[ℂ] H} (hYB : ∀ a, ‖Y a * B - B * Y a‖ ≤ ε') {J : ℕ} (hJ : 1 ≤ J) :
    ∃ (φ : H) (y : ι → ℝ), ‖φ‖ = 1 ∧ (∀ a, |y a| ≤ 1) ∧ ∀ ψ : H, ‖ψ‖ = 1 →
      (⟪ψ, B ψ⟫_ℂ).re - Fintype.card ι * (16 / J + J * (ε' + 4 * Fintype.card ι * ε))
        ≤ (⟪φ, B φ⟫_ℂ).re - ∑ a, ‖Y a φ - (y a : ℂ) • φ‖ ^ 2 := by
  classical
  obtain ⟨φ₀, hφ₀, hmax⟩ := exists_unit_max_re_inner B
  set M : ℝ := (Fintype.card ι : ℝ) with hM
  set E : ℝ := 16 / J + J * (ε' + 4 * M * ε) with hE
  suffices hind : ∀ s : Finset ι, ∃ (φ : H) (y : ι → ℝ), ‖φ‖ = 1 ∧ (∀ a, |y a| ≤ 1) ∧
      (⟪φ₀, B φ₀⟫_ℂ).re - s.card * E ≤ (⟪φ, B φ⟫_ℂ).re - ∑ a ∈ s, ‖Y a φ - (y a : ℂ) • φ‖ ^ 2 by
    obtain ⟨φ, y, h1, h2, h3⟩ := hind univ
    refine ⟨φ, y, h1, h2, fun ψ hψ => le_trans ?_ h3⟩
    rw [card_univ, ← hM]
    linarith only [hmax ψ hψ]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨φ₀, 0, hφ₀, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨φ, y, hφ, hy, hle⟩ := ih
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hYY a a)
    have hcard : (s.card : ℝ) ≤ M := Nat.cast_le.2 (card_le_univ s)
    let C : ι → H →L[ℂ] H := fun b => Y b - (y b : ℂ) • 1
    have hCapp : ∀ b x, C b x = Y b x - (y b : ℂ) • x := fun b x => by simp [C]
    have hCsym : ∀ b (x z : H), ⟪C b x, z⟫_ℂ = ⟪x, C b z⟫_ℂ := by
      intro b x z
      rw [hCapp, hCapp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        show ⟪Y b x, z⟫_ℂ = ⟪x, Y b z⟫_ℂ from (hY b).isSymmetric x z]
    have hCn : ∀ b, ‖C b‖ ≤ 2 := by
      intro b
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(y b : ℂ) • (1 : H →L[ℂ] H)‖ ≤ 1 := by
        refine (norm_smul_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hy b) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith only [hY1 b, h1]
    let X : H →L[ℂ] H := B - ∑ b ∈ s, C b * C b
    have hXq : ∀ x : H, (⟪x, X x⟫_ℂ).re = (⟪x, B x⟫_ℂ).re - ∑ b ∈ s, ‖Y b x - (y b : ℂ) • x‖ ^ 2 := by
      intro x
      have h1 : X x = B x - ∑ b ∈ s, C b (C b x) := by simp [X]
      rw [h1, inner_sub_right, inner_sum, sub_re, Complex.re_sum]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [← hCsym, ← hCapp]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (C b x)
    have hcomm : ‖Y a * X - X * Y a‖ ≤ ε' + 4 * M * ε := by
      have h1 : Y a * X - X * Y a
          = (Y a * B - B * Y a) - ∑ b ∈ s, (Y a * (C b * C b) - (C b * C b) * Y a) := by
        simp only [X, mul_sub, sub_mul, mul_sum, sum_mul, sum_sub_distrib]
        abel
      have h2 : ∀ b ∈ s, ‖Y a * (C b * C b) - (C b * C b) * Y a‖ ≤ 4 * ε := by
        intro b _
        have h3 : Y a * C b - C b * Y a = Y a * Y b - Y b * Y a := by
          simp only [C, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
          abel
        have h4 : Y a * (C b * C b) - (C b * C b) * Y a
            = (Y a * C b - C b * Y a) * C b + C b * (Y a * C b - C b * Y a) := by
          simp only [mul_sub, sub_mul, mul_assoc]
          abel
        rw [h4, h3]
        calc _ ≤ ‖Y a * Y b - Y b * Y a‖ * ‖C b‖ + ‖C b‖ * ‖Y a * Y b - Y b * Y a‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ ≤ ε * 2 + 2 * ε := by
              gcongr <;> first | exact hYY a b | exact hCn b
          _ = 4 * ε := by ring
      rw [h1]
      refine (norm_sub_le _ _).trans (add_le_add (hYB a) ?_)
      refine (norm_sum_le_of_le s h2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hcard hε]
    obtain ⟨φ', t, hφ', ht, hstep⟩ := exists_near_eigenvector_step (hY a) (hY1 a) X hJ hφ
    refine ⟨φ', Function.update y a t, hφ', fun b => ?_, ?_⟩
    · by_cases hb : b = a
      · subst hb
        simpa using ht
      · simpa [Function.update_of_ne hb] using hy b
    · have hsum : ∑ b ∈ s, ‖Y b φ' - ((Function.update y a t b : ℝ) : ℂ) • φ'‖ ^ 2
          = ∑ b ∈ s, ‖Y b φ' - (y b : ℂ) • φ'‖ ^ 2 :=
        sum_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]
      rw [sum_insert ha, hsum, Function.update_self, card_insert_of_notMem ha]
      rw [hXq, hXq] at hstep
      have hJ' : (J : ℝ) * ‖Y a * X - X * Y a‖ ≤ J * (ε' + 4 * M * ε) :=
        mul_le_mul_of_nonneg_left hcomm (Nat.cast_nonneg J)
      push_cast
      rw [hE] at hle ⊢
      linarith only [hle, hstep, hJ']

/-- The vector of `exists_near_joint_eigenvector` nearly maximises `re ⟪ψ, B ψ⟫` over unit vectors, and the
squared distances `‖Y a φ - y a φ‖ ^ 2` have a small sum; both errors are at most
`M * (16 / J + J * (ε' + 4 * M * ε))`. -/
theorem exists_near_joint_eigenvector_split [FiniteDimensional ℂ H] [CompleteSpace H] [Nontrivial H]
    {ι : Type*} [Fintype ι] {Y : ι → H →L[ℂ] H} (hY : ∀ a, IsSelfAdjoint (Y a)) (hY1 : ∀ a, ‖Y a‖ ≤ 1)
    {ε ε' : ℝ} (hYY : ∀ a b, ‖Y a * Y b - Y b * Y a‖ ≤ ε)
    {B : H →L[ℂ] H} (hYB : ∀ a, ‖Y a * B - B * Y a‖ ≤ ε') {J : ℕ} (hJ : 1 ≤ J) :
    ∃ (φ : H) (y : ι → ℝ), ‖φ‖ = 1 ∧ (∀ a, |y a| ≤ 1) ∧
      ∑ a, ‖Y a φ - (y a : ℂ) • φ‖ ^ 2
        ≤ Fintype.card ι * (16 / J + J * (ε' + 4 * Fintype.card ι * ε)) ∧
      ∀ ψ : H, ‖ψ‖ = 1 → (⟪ψ, B ψ⟫_ℂ).re
        ≤ (⟪φ, B φ⟫_ℂ).re + Fintype.card ι * (16 / J + J * (ε' + 4 * Fintype.card ι * ε)) := by
  obtain ⟨φ, y, hφ, hy, h⟩ := exists_near_joint_eigenvector hY hY1 hYY hYB hJ
  refine ⟨φ, y, hφ, hy, by linarith only [h φ hφ], fun ψ hψ => ?_⟩
  have : 0 ≤ ∑ a, ‖Y a φ - (y a : ℂ) • φ‖ ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  linarith only [h ψ hψ, this]

/-! ### Commutators with a square root -/

/-- If `re ⟪v, S v⟫ ≥ s ‖v‖ ^ 2` for all `v`, with `s > 0`, then `‖Z‖ ≤ ‖Z * S + S * Z‖ / (2 * s)` for every
operator `Z`. -/
theorem norm_le_norm_mul_add_mul_div [FiniteDimensional ℂ H] [CompleteSpace H] (Z S : H →L[ℂ] H) {s : ℝ}
    (hs : 0 < s) (hS : ∀ v : H, s * ‖v‖ ^ 2 ≤ (⟪v, S v⟫_ℂ).re) : ‖Z‖ ≤ ‖Z * S + S * Z‖ / (2 * s) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [Subsingleton.elim Z 0, norm_zero]
    positivity
  have : ProperSpace H := FiniteDimensional.proper_rclike ℂ H
  -- a unit vector at which the norm of `Z` is attained
  obtain ⟨v, hv, hZv⟩ : ∃ v : H, ‖v‖ = 1 ∧ ‖Z v‖ = ‖Z‖ := by
    obtain ⟨φ, hφ, hmax⟩ := exists_unit_max_re_inner (ContinuousLinearMap.adjoint Z * Z)
    have hq : ∀ x, (⟪x, (ContinuousLinearMap.adjoint Z * Z) x⟫_ℂ).re = ‖Z x‖ ^ 2 := by
      intro x
      rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (Z x)
    refine ⟨φ, hφ, le_antisymm (by simpa [hφ] using Z.le_opNorm φ) ?_⟩
    refine Z.opNorm_le_bound (norm_nonneg _) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 := hmax (((‖x‖ : ℂ)⁻¹) • x) (norm_smul_inv_norm (𝕜 := ℂ) hx)
    rw [hq, hq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), map_smul, norm_smul, norm_inv, Complex.norm_real,
      norm_norm, inv_mul_le_iff₀ hxpos] at h1
    linarith only [h1]
  set n : ℝ := ‖Z‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hZZ : ContinuousLinearMap.adjoint Z (Z v) = ((n ^ 2 : ℝ) : ℂ) • v := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    have h1 : ‖ContinuousLinearMap.adjoint Z (Z v)‖ ≤ n ^ 2 := by
      refine ((ContinuousLinearMap.adjoint Z).le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map, hZv, sq]
    have h2 : (⟪ContinuousLinearMap.adjoint Z (Z v), ((n ^ 2 : ℝ) : ℂ) • v⟫_ℂ).re = n ^ 2 * n ^ 2 := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ContinuousLinearMap.adjoint_inner_left]
      congr 1
      rw [← hZv]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (Z v)
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, h2, norm_smul, hv, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg n)]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith only [h3]
  have h1 : (⟪Z v, (Z * S + S * Z) v⟫_ℂ).re = n ^ 2 * (⟪v, S v⟫_ℂ).re + (⟪Z v, S (Z v)⟫_ℂ).re := by
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, hZZ, inner_smul_left, Complex.conj_ofReal,
      add_re, Complex.re_ofReal_mul]
  have h2 : (⟪Z v, (Z * S + S * Z) v⟫_ℂ).re ≤ n * ‖Z * S + S * Z‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hZv]
    refine mul_le_mul_of_nonneg_left ?_ hn0
    simpa [hv] using (Z * S + S * Z).le_opNorm v
  have h3 := hS v
  have h4 := hS (Z v)
  rw [hv] at h3
  rw [hZv] at h4
  have h5 : n * (n * (2 * s)) ≤ n * ‖Z * S + S * Z‖ := by
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg n)
    linarith only [this, h1, h2, h4]
  rcases hn0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left h5 h0

/-- If `re ⟪v, S v⟫ ≥ s ‖v‖ ^ 2` for all `v`, with `s > 0`, then commutators with `S` are bounded by commutators
with `S * S`. -/
theorem norm_commutator_le_of_mul_self [FiniteDimensional ℂ H] [CompleteSpace H] (Y S : H →L[ℂ] H) {s : ℝ}
    (hs : 0 < s) (hS : ∀ v : H, s * ‖v‖ ^ 2 ≤ (⟪v, S v⟫_ℂ).re) :
    ‖Y * S - S * Y‖ ≤ ‖Y * (S * S) - (S * S) * Y‖ / (2 * s) := by
  have h1 : (Y * S - S * Y) * S + S * (Y * S - S * Y) = Y * (S * S) - (S * S) * Y := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [← h1]
  exact norm_le_norm_mul_add_mul_div _ _ hs hS

/-! ### Operators bounded below by a positive multiple of the identity -/

/-- `h • 1 ≤ A` gives `h ‖v‖ ^ 2 ≤ re ⟪v, A v⟫`. -/
theorem mul_norm_sq_le_re_inner_of_smul_one_le {A : H →L[ℂ] H} {h : ℝ} (hA : h • (1 : H →L[ℂ] H) ≤ A) (v : H) :
    h * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := by
  have h1 := (ContinuousLinearMap.le_def.1 hA).re_inner_nonneg_right v
  have h2 : (h • (1 : H →L[ℂ] H)) v = (h : ℂ) • v := by simp
  rw [sub_apply, h2, inner_sub_right, inner_smul_right, RCLike.re_eq_complex_re, sub_re,
    Complex.re_ofReal_mul, show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at h1
  linarith only [h1]

/-- An operator above a nonnegative multiple of the identity is nonnegative. -/
theorem nonneg_of_smul_one_le {A : H →L[ℂ] H} {h : ℝ} (hh : 0 ≤ h) (hA : h • (1 : H →L[ℂ] H) ≤ A) : 0 ≤ A := by
  refine le_trans ?_ hA
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have h1 := (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).smul_of_nonneg (c := (h : ℂ))
    (by exact_mod_cast hh)
  have h2 : (h : ℂ) • (1 : H →L[ℂ] H) = h • (1 : H →L[ℂ] H) := by ext; simp
  rwa [h2] at h1

section Powers

variable [CompleteSpace H]

/-- The spectrum of an operator above `h • 1` lies in `[h, ∞)`. -/
theorem le_of_mem_spectrum_of_smul_one_le {A : H →L[ℂ] H} {h : ℝ} (hh : 0 ≤ h) (hA : h • (1 : H →L[ℂ] H) ≤ A)
    {x : ℝ} (hx : x ∈ spectrum ℝ A) : h ≤ x := by
  have hsa : IsSelfAdjoint A := .of_nonneg (nonneg_of_smul_one_le hh hA)
  exact (algebraMap_le_iff_le_spectrum (a := A) hsa).1 (by rwa [Algebra.algebraMap_eq_smul_one]) x hx

/-- `x ↦ x ^ p` is continuous on the spectrum of an operator above `h • 1`, `h > 0`. -/
theorem continuousOn_rpow_spectrum {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h) (hA : h • (1 : H →L[ℂ] H) ≤ A) (p : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ p) (spectrum ℝ A) :=
  continuousOn_id.rpow_const fun _ hx => Or.inl (hh.trans_le (le_of_mem_spectrum_of_smul_one_le hh.le hA hx)).ne'

/-- For `h • 1 ≤ A` with `h > 0`, Mathlib's power `A ^ p` is the real functional calculus of `x ↦ x ^ p`. -/
theorem rpow_eq_cfc_of_smul_one_le {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h) (hA : h • (1 : H →L[ℂ] H) ≤ A) (p : ℝ) :
    A ^ p = cfc (fun x : ℝ => x ^ p) A :=
  CFC.rpow_eq_cfc_real (nonneg_of_smul_one_le hh.le hA)

/-- Powers multiply: `A ^ p * A ^ q = A ^ (p + q)`, in terms of the functional calculus. -/
theorem cfc_rpow_mul_cfc_rpow {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h) (hA : h • (1 : H →L[ℂ] H) ≤ A) (p q : ℝ) :
    cfc (fun x : ℝ => x ^ p) A * cfc (fun x : ℝ => x ^ q) A = cfc (fun x : ℝ => x ^ (p + q)) A := by
  rw [← cfc_mul _ _ A (continuousOn_rpow_spectrum hh hA p) (continuousOn_rpow_spectrum hh hA q)]
  exact cfc_congr fun x hx =>
    (Real.rpow_add (hh.trans_le (le_of_mem_spectrum_of_smul_one_le hh.le hA hx)) p q).symm

/-- `h ^ p • 1 ≤ A ^ p` for `p ≥ 0`. -/
theorem smul_one_le_cfc_rpow {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h) (hA : h • (1 : H →L[ℂ] H) ≤ A) {p : ℝ}
    (hp : 0 ≤ p) : (h ^ p) • (1 : H →L[ℂ] H) ≤ cfc (fun x : ℝ => x ^ p) A := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_le_cfc _ _ A
    (fun x hx => Real.rpow_le_rpow hh.le (le_of_mem_spectrum_of_smul_one_le hh.le hA hx) hp)
    (continuousOn_rpow_spectrum hh hA p) (.of_nonneg (nonneg_of_smul_one_le hh.le hA))

/-- `‖A ^ (-p)‖ ≤ h ^ (-p)` for `p ≥ 0`. -/
theorem norm_cfc_rpow_neg_le {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h) (hA : h • (1 : H →L[ℂ] H) ≤ A) {p : ℝ}
    (hp : 0 ≤ p) : ‖cfc (fun x : ℝ => x ^ (-p)) A‖ ≤ h ^ (-p) := by
  refine norm_cfc_le (Real.rpow_nonneg hh.le _) fun x hx => ?_
  have hx' := le_of_mem_spectrum_of_smul_one_le hh.le hA hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh.le.trans hx') _)]
  exact Real.rpow_le_rpow_of_nonpos hh hx' (neg_nonpos.2 hp)

variable [FiniteDimensional ℂ H]

/-- **Commutator with a square root.** If `h • 1 ≤ A` with `h > 0`, then for every operator `Y`
`‖Y * √A - √A * Y‖ ≤ ‖Y * A - A * Y‖ / (2 * √h)`. -/
theorem norm_commutator_sqrt_le (Y : H →L[ℂ] H) {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h)
    (hA : h • (1 : H →L[ℂ] H) ≤ A) :
    ‖Y * CFC.sqrt A - CFC.sqrt A * Y‖ ≤ ‖Y * A - A * Y‖ / (2 * √h) := by
  have hA0 := nonneg_of_smul_one_le hh.le hA
  have h1 : √h • (1 : H →L[ℂ] H) ≤ CFC.sqrt A := by
    rw [CFC.sqrt_eq_rpow, rpow_eq_cfc_of_smul_one_le hh hA, Real.sqrt_eq_rpow]
    exact smul_one_le_cfc_rpow hh hA (by norm_num)
  have h2 := norm_commutator_le_of_mul_self Y (CFC.sqrt A) (Real.sqrt_pos.2 hh)
    (mul_norm_sq_le_re_inner_of_smul_one_le h1)
  rwa [CFC.sqrt_mul_sqrt_self A hA0] at h2

/-- Commutator with a positive power `r = (1 / 2) ^ m`: if `h • 1 ≤ A` with `h > 0`, then
`‖Y * A ^ r - A ^ r * Y‖ ≤ r * h ^ (r - 1) * ‖Y * A - A * Y‖`. -/
theorem norm_commutator_cfc_rpow_le (Y : H →L[ℂ] H) {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h)
    (hA : h • (1 : H →L[ℂ] H) ≤ A) (m : ℕ) {r : ℝ} (hr : r = (1 / 2) ^ m) :
    ‖Y * cfc (fun x : ℝ => x ^ r) A - cfc (fun x : ℝ => x ^ r) A * Y‖
      ≤ r * h ^ (r - 1) * ‖Y * A - A * Y‖ := by
  induction m generalizing r with
  | zero =>
    have h1 : cfc (fun x : ℝ => x ^ r) A = A := by
      simp only [hr, pow_zero, Real.rpow_one]
      exact cfc_id' ℝ A (.of_nonneg (nonneg_of_smul_one_le hh.le hA))
    rw [h1, hr]
    simp
  | succ m ih =>
    have hr0 : 0 < r := by rw [hr]; positivity
    have h2r : r + r = (1 / 2) ^ m := by rw [hr, pow_succ]; ring
    have h1 := norm_commutator_le_of_mul_self Y (cfc (fun x : ℝ => x ^ r) A) (Real.rpow_pos_of_pos hh r)
      (mul_norm_sq_le_re_inner_of_smul_one_le (smul_one_le_cfc_rpow hh hA hr0.le))
    rw [cfc_rpow_mul_cfc_rpow hh hA] at h1
    refine h1.trans ?_
    have hpos : 0 < 2 * h ^ r := by positivity
    rw [div_le_iff₀ hpos]
    refine (ih h2r).trans (le_of_eq ?_)
    have h3 : h ^ (r + r - 1) = h ^ (r - 1) * h ^ r := by rw [← Real.rpow_add hh]; ring_nf
    rw [h3]
    ring

/-- **Commutator with a negative power.** If `h • 1 ≤ A` with `h > 0` and `r = (1 / 2) ^ m`, then for every
operator `Y` `‖Y * A ^ (-r) - A ^ (-r) * Y‖ ≤ r * h ^ (-1 - r) * ‖Y * A - A * Y‖`, where `A ^ (-r)` is the
functional calculus of `x ↦ x ^ (-r)`. -/
theorem norm_commutator_cfc_rpow_neg_le (Y : H →L[ℂ] H) {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h)
    (hA : h • (1 : H →L[ℂ] H) ≤ A) (m : ℕ) {r : ℝ} (hr : r = (1 / 2) ^ m) :
    ‖Y * cfc (fun x : ℝ => x ^ (-r)) A - cfc (fun x : ℝ => x ^ (-r)) A * Y‖
      ≤ r * h ^ (-1 - r) * ‖Y * A - A * Y‖ := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsa : IsSelfAdjoint A := .of_nonneg (nonneg_of_smul_one_le hh.le hA)
  have h0 : cfc (fun x : ℝ => x ^ (0 : ℝ)) A = 1 := by
    simp only [Real.rpow_zero]
    exact cfc_const_one ℝ A hsa
  have hPN := cfc_rpow_mul_cfc_rpow hh hA r (-r)
  have hNP := cfc_rpow_mul_cfc_rpow hh hA (-r) r
  rw [add_neg_cancel, h0] at hPN
  rw [neg_add_cancel, h0] at hNP
  have hcomm := norm_commutator_cfc_rpow_le Y hh hA m hr
  have hnorm := norm_cfc_rpow_neg_le hh hA hr0.le
  set P := cfc (fun x : ℝ => x ^ r) A
  set N := cfc (fun x : ℝ => x ^ (-r)) A
  have h1 : Y * N - N * Y = -(N * (Y * P - P * Y) * N) := by
    calc Y * N - N * Y = (N * P) * Y * N - N * Y * (P * N) := by rw [hNP, hPN, one_mul, mul_one]
      _ = -(N * (Y * P - P * Y) * N) := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
  rw [h1, norm_neg]
  calc ‖N * (Y * P - P * Y) * N‖ ≤ ‖N‖ * ‖Y * P - P * Y‖ * ‖N‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ h ^ (-r) * (r * h ^ (r - 1) * ‖Y * A - A * Y‖) * h ^ (-r) := by gcongr
    _ = r * h ^ (-1 - r) * ‖Y * A - A * Y‖ := by
      have h3 : h ^ (-1 - r) = h ^ (-r) * h ^ (r - 1) * h ^ (-r) := by
        rw [← Real.rpow_add hh, ← Real.rpow_add hh]
        ring_nf
      rw [h3]
      ring

/-- `norm_commutator_cfc_rpow_neg_le` for Mathlib's power `A ^ (-r)`. -/
theorem norm_commutator_rpow_neg_le (Y : H →L[ℂ] H) {A : H →L[ℂ] H} {h : ℝ} (hh : 0 < h)
    (hA : h • (1 : H →L[ℂ] H) ≤ A) (m : ℕ) {r : ℝ} (hr : r = (1 / 2) ^ m) :
    ‖Y * A ^ (-r) - A ^ (-r) * Y‖ ≤ r * h ^ (-1 - r) * ‖Y * A - A * Y‖ := by
  rw [rpow_eq_cfc_of_smul_one_le hh hA]
  exact norm_commutator_cfc_rpow_neg_le Y hh hA m hr

omit [FiniteDimensional ℂ H] in
/-- For `Q ≥ 0`, `h > 0` and `b ≥ 0`, the functional calculus of `u ↦ (h + b * u) ^ p` at `Q` is the one of
`x ↦ x ^ p` at `h • 1 + b • Q`. -/
theorem cfc_affine_rpow_eq {Q : H →L[ℂ] H} (hQ : 0 ≤ Q) {h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (p : ℝ) :
    cfc (fun u : ℝ => (h + b * u) ^ p) Q = cfc (fun x : ℝ => x ^ p) (h • (1 : H →L[ℂ] H) + b • Q) := by
  have hsa : IsSelfAdjoint Q := .of_nonneg hQ
  have hpos : ∀ u ∈ spectrum ℝ Q, 0 < h + b * u := fun u hu =>
    add_pos_of_pos_of_nonneg hh (mul_nonneg hb (spectrum_nonneg_of_nonneg hQ hu))
  have h1 : cfc (fun u : ℝ => h + b * u) Q = h • (1 : H →L[ℂ] H) + b • Q := by
    rw [cfc_const_add h (fun u => b * u) Q (by fun_prop) hsa, cfc_const_mul_id b Q hsa,
      Algebra.algebraMap_eq_smul_one]
  rw [← h1]
  refine cfc_comp' (fun x : ℝ => x ^ p) (fun u : ℝ => h + b * u) Q ?_ (by fun_prop) hsa
  refine continuousOn_id.rpow_const ?_
  rintro _ ⟨u, hu, rfl⟩
  exact Or.inl (hpos u hu).ne'

/-- **Commutator with `(h + b * Q) ^ (-r)`**, for `Q ≥ 0`, `h > 0`, `b ≥ 0` and `r = (1 / 2) ^ m`: its norm is at
most `r * h ^ (-1 - r) * b * ‖Y * Q - Q * Y‖`. -/
theorem norm_commutator_cfc_affine_rpow_neg_le (Y : H →L[ℂ] H) {Q : H →L[ℂ] H} (hQ : 0 ≤ Q) {h b : ℝ}
    (hh : 0 < h) (hb : 0 ≤ b) (m : ℕ) {r : ℝ} (hr : r = (1 / 2) ^ m) :
    ‖Y * cfc (fun u : ℝ => (h + b * u) ^ (-r)) Q - cfc (fun u : ℝ => (h + b * u) ^ (-r)) Q * Y‖
      ≤ r * h ^ (-1 - r) * b * ‖Y * Q - Q * Y‖ := by
  have hA : h • (1 : H →L[ℂ] H) ≤ h • (1 : H →L[ℂ] H) + b • Q := by
    refine le_add_of_nonneg_right ?_
    rw [← cfc_const_mul_id b Q (.of_nonneg hQ)]
    exact cfc_nonneg fun u hu => mul_nonneg hb (spectrum_nonneg_of_nonneg hQ hu)
  have h1 := norm_commutator_cfc_rpow_neg_le Y hh hA m hr
  have h2 : Y * (h • (1 : H →L[ℂ] H) + b • Q) - (h • (1 : H →L[ℂ] H) + b • Q) * Y = b • (Y * Q - Q * Y) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
    abel
  rw [h2, norm_smul, Real.norm_of_nonneg hb] at h1
  rw [cfc_affine_rpow_eq hQ hh hb]
  linarith only [h1]

end Powers

/-! ### Continuity in the operator -/

section Continuity

variable [CompleteSpace H] {G : Type*} [TopologicalSpace G]

/-- If `Q` is continuous, all `Q g` are self-adjoint with spectrum in one compact set `s`, and `f` is continuous on
`s`, then `g ↦ cfc f (Q g)` is continuous. -/
theorem continuous_cfc_of_spectrum_subset {Q : G → H →L[ℂ] H} (hQ : Continuous Q)
    (hsa : ∀ g, IsSelfAdjoint (Q g)) {s : Set ℝ} (hs : IsCompact s) (hspec : ∀ g, spectrum ℝ (Q g) ⊆ s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) : Continuous fun g => cfc f (Q g) :=
  hQ.cfc' hs f hspec hf hsa

/-- If `Q` is continuous and `h • 1 ≤ Q g` for all `g`, with `h > 0`, then every real power of `Q g` is continuous
in `g`. -/
theorem continuous_cfc_rpow {Q : G → H →L[ℂ] H} (hQ : Continuous Q) {h : ℝ} (hh : 0 < h)
    (hQh : ∀ g, h • (1 : H →L[ℂ] H) ≤ Q g) (p : ℝ) : Continuous fun g => cfc (fun x : ℝ => x ^ p) (Q g) := by
  refine Continuous.cfc_of_mem_nhdsSet (s := Set.Ioi 0) _ ?_ hQ
    (fun g => .of_nonneg (nonneg_of_smul_one_le hh.le (hQh g))) ?_
  · refine isOpen_Ioi.mem_nhdsSet.2 (Set.iUnion_subset fun g x hx => ?_)
    exact hh.trans_le (le_of_mem_spectrum_of_smul_one_le hh.le (hQh g) hx)
  · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)

/-- If `Q` is continuous and `Q g ≥ 0` for all `g`, then `(h + b * Q g) ^ p` is continuous in `g`, for `h > 0`,
`b ≥ 0` and every real `p`. -/
theorem continuous_cfc_affine_rpow {Q : G → H →L[ℂ] H} (hQ : Continuous Q) (hQ0 : ∀ g, 0 ≤ Q g) {h b : ℝ}
    (hh : 0 < h) (hb : 0 ≤ b) (p : ℝ) : Continuous fun g => cfc (fun u : ℝ => (h + b * u) ^ p) (Q g) := by
  have hopen : IsOpen {u : ℝ | 0 < h + b * u} := isOpen_lt continuous_const (by fun_prop)
  refine Continuous.cfc_of_mem_nhdsSet (s := {u : ℝ | 0 < h + b * u}) _ ?_ hQ (fun g => .of_nonneg (hQ0 g)) ?_
  · refine hopen.mem_nhdsSet.2 (Set.iUnion_subset fun g u hu => ?_)
    exact add_pos_of_pos_of_nonneg hh (mul_nonneg hb (spectrum_nonneg_of_nonneg (hQ0 g) hu))
  · exact ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (ne_of_gt hu)

/-- `T ↦ T ^ p` is continuous on the operators `T` with `h • 1 ≤ T`, for `h > 0` and every real `p`. -/
theorem continuousOn_cfc_rpow {h : ℝ} (hh : 0 < h) (p : ℝ) :
    ContinuousOn (fun T : H →L[ℂ] H => cfc (fun x : ℝ => x ^ p) T) {T | h • (1 : H →L[ℂ] H) ≤ T} := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_cfc_rpow continuous_subtype_val hh (fun T => T.2) p

end Continuity

/-! ### The functional calculus at one vector

On a finite-dimensional space the spectrum is finite, so every real function is continuous on it and no continuity
hypothesis is needed. -/

section Vector

variable [FiniteDimensional ℂ H] [CompleteSpace H]

/-- The real spectrum of an operator on a finite-dimensional space is finite. -/
theorem finite_real_spectrum_operator (A : H →L[ℂ] H) : (spectrum ℝ A).Finite := by
  have h : (spectrum ℂ A).Finite := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact Module.End.finite_spectrum _
  rw [← spectrum.preimage_algebraMap ℂ]
  exact h.preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

/-- On a finite-dimensional space every real function is continuous on the spectrum. -/
theorem continuousOn_real_spectrum (A : H →L[ℂ] H) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (finite_real_spectrum_operator A).continuousOn f

/-- `(f(A) - f(y)) φ = g(A) (A - y) φ` with the difference quotient `g(x) = (f(x) - f(y)) / (x - y)`. -/
theorem cfc_apply_sub_smul {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (y : ℝ) (φ : H) :
    cfc f A φ - (f y : ℂ) • φ = cfc (fun x : ℝ => (f x - f y) / (x - y)) A (A φ - (y : ℂ) • φ) := by
  have hc := continuousOn_real_spectrum A
  have h1 : cfc (fun x : ℝ => (f x - f y) / (x - y)) A * (A - algebraMap ℝ (H →L[ℂ] H) y)
      = cfc f A - algebraMap ℝ (H →L[ℂ] H) (f y) := by
    have h2 : cfc (fun x : ℝ => x - y) A = A - algebraMap ℝ (H →L[ℂ] H) y := by
      rw [cfc_sub (fun x : ℝ => x) (fun _ => y) A (hc _) (hc _), cfc_id' ℝ A hA, cfc_const y A hA]
    have h3 : cfc (fun x : ℝ => f x - f y) A = cfc f A - algebraMap ℝ (H →L[ℂ] H) (f y) := by
      rw [cfc_sub f (fun _ => f y) A (hc _) (hc _), cfc_const (f y) A hA]
    rw [← h2, ← h3, ← cfc_mul _ _ A (hc _) (hc _)]
    refine cfc_congr fun x _ => ?_
    rcases eq_or_ne x y with rfl | h
    · simp
    · exact div_mul_cancel₀ _ (sub_ne_zero.2 h)
  have h5 : ∀ c : ℝ, (algebraMap ℝ (H →L[ℂ] H) c) φ = (c : ℂ) • φ := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  rw [← h5, ← h5]
  exact (congrArg (fun T : H →L[ℂ] H => T φ) h1).symm

omit [FiniteDimensional ℂ H] in
/-- The functional calculus on an eigenvector: if `T y = v y`, then `f(T) y = f(v) y` for every `f` that is
continuous on the spectrum of `T`. -/
theorem cfc_apply_of_eigenvector_of_continuousOn {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : ℝ} {y : H}
    (hy : T y = (v : ℂ) • y) {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) : cfc f T y = ((f v : ℝ) : ℂ) • y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [map_zero, smul_zero]
  have halg : ∀ r : ℝ, (algebraMap ℝ (H →L[ℂ] H) r) y = (r : ℂ) • y := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hv : v ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h1 : (u : H →L[ℂ] H) y = 0 := by
      rw [hu, _root_.sub_apply, halg, hy, sub_self]
    have h2 : ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) y = 0 := by
      rw [mul_apply_eq_comp, h1, map_zero]
    rw [Units.inv_mul] at h2
    exact hy0 h2
  have key : ∀ g : C(spectrum ℝ T, ℝ), cfcHom hT g y = ((g ⟨v, hv⟩ : ℝ) : ℂ) • y := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      have h1 : cfcHom hT (ContinuousMap.const _ r) = algebraMap ℝ (H →L[ℂ] H) r := AlgHomClass.commutes (cfcHom hT) r
      rw [h1, halg]
      rfl
    | id =>
      rw [cfcHom_id]
      exact hy
    | star_id =>
      rw [map_star, cfcHom_id, hT.star_eq]
      exact hy
    | add f g hf hg =>
      rw [map_add, _root_.add_apply, hf, hg, ContinuousMap.add_apply, Complex.ofReal_add, add_smul]
    | mul f g hf hg =>
      rw [map_mul, mul_apply_eq_comp, hg, map_smul, hf, smul_smul, ContinuousMap.mul_apply, Complex.ofReal_mul,
        mul_comm]
    | frequently f hf =>
      have h1 : Continuous fun g : C(spectrum ℝ T, ℝ) => cfcHom hT g y :=
        (ContinuousLinearMap.apply ℂ H y).continuous.comp (cfcHom_continuous hT)
      have h2 : Continuous fun g : C(spectrum ℝ T, ℝ) => ((g ⟨v, hv⟩ : ℝ) : ℂ) • y := by fun_prop
      exact hf.mem_of_closed (isClosed_eq h1 h2)
  rw [cfc_apply f T hT hf]
  exact key _

/-- **The functional calculus at an eigenvector.** If `A` is self-adjoint and `A v = μ v`, then `f(A) v = f(μ) v`,
for every function `f`. -/
theorem cfc_apply_of_eigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {v : H} {μ : ℝ}
    (hv : A v = (μ : ℂ) • v) (f : ℝ → ℝ) : cfc f A v = (f μ : ℂ) • v :=
  cfc_apply_of_eigenvector_of_continuousOn hA hv (continuousOn_real_spectrum A f)

/-- If `|f(x) - f(y)| ≤ K |x - y|` for all `x` in the spectrum of the self-adjoint operator `A`, then
`‖f(A) φ - f(y) φ‖ ≤ K ‖A φ - y φ‖` for every vector `φ`. -/
theorem norm_cfc_apply_sub_smul_le {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ} {y K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x ∈ spectrum ℝ A, |f x - f y| ≤ K * |x - y|) (φ : H) :
    ‖cfc f A φ - (f y : ℂ) • φ‖ ≤ K * ‖A φ - (y : ℂ) • φ‖ := by
  rw [cfc_apply_sub_smul hA]
  refine ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le hK fun x hx => ?_) _
  rw [Real.norm_eq_abs, abs_div]
  exact div_le_of_le_mul₀ (abs_nonneg _) hK (hf x hx)

/-- If a linear map `J` satisfies `A J = J A'` for self-adjoint `A` and `A'`, then `f(A) J = J f(A')`. -/
theorem cfc_apply_of_intertwine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (J : E →ₗ[ℂ] H) {A : H →L[ℂ] H} {A' : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A') (h : ∀ x, A (J x) = J (A' x)) (f : ℝ → ℝ) (x : E) :
    cfc f A (J x) = J (cfc f A' x) := by
  have hs : (A' : E →ₗ[ℂ] E).IsSymmetric := fun x y => hA'.isSymmetric x y
  let b := hs.eigenvectorBasis rfl
  have key : ((cfc f A : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ J = J ∘ₗ ((cfc f A' : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
    refine b.toBasis.ext fun i => ?_
    have hi : A' (b i) = ((hs.eigenvalues rfl i : ℝ) : ℂ) • b i := hs.apply_eigenvectorBasis rfl i
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
    rw [cfc_apply_of_eigenvector hA' hi f, cfc_apply_of_eigenvector hA (by rw [h, hi, map_smul]) f, map_smul]
  exact LinearMap.congr_fun key x

/-- **The functional calculus and restriction to an invariant subspace.** Let `J : E → H` be a linear isometry, for
example the inclusion of a subspace, and let `A J = J A'` with `A` and `A'` self-adjoint. Then
`f(A) J = J f(A')` for every function `f`. -/
theorem cfc_comp_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] (J : E →ₗᵢ[ℂ] H) {A : H →L[ℂ] H} {A' : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hA' : IsSelfAdjoint A') (h : ∀ x, A (J x) = J (A' x)) (f : ℝ → ℝ) (x : E) :
    cfc f A (J x) = J (cfc f A' x) :=
  cfc_apply_of_intertwine J.toLinearMap hA hA' h f x

end Vector

/-! ### Upper bounds by a multiple of the identity, and averages -/

section Average

/-- `B ≤ b • 1` gives `re ⟪ψ, B ψ⟫ ≤ b` for unit vectors `ψ`. -/
theorem re_inner_le_of_le_smul_one {B : H →L[ℂ] H} {b : ℝ} (hB : B ≤ b • (1 : H →L[ℂ] H)) {ψ : H}
    (hψ : ‖ψ‖ = 1) : (⟪ψ, B ψ⟫_ℂ).re ≤ b := by
  have h1 := (ContinuousLinearMap.le_def.1 hB).re_inner_nonneg_right ψ
  have h2 : (b • (1 : H →L[ℂ] H)) ψ = (b : ℂ) • ψ := by simp
  rw [sub_apply, h2, inner_sub_right, inner_smul_right, RCLike.re_eq_complex_re, sub_re,
    Complex.re_ofReal_mul, show (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) ψ, hψ] at h1
  linarith only [h1]

/-- If `B` is self-adjoint and `re ⟪ψ, B ψ⟫ ≤ b` for all unit vectors `ψ`, then `B ≤ b • 1`. -/
theorem le_smul_one_of_re_inner_le [CompleteSpace H] {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) {b : ℝ}
    (h : ∀ ψ : H, ‖ψ‖ = 1 → (⟪ψ, B ψ⟫_ℂ).re ≤ b) : B ≤ b • (1 : H →L[ℂ] H) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨((IsSelfAdjoint.all b).smul (IsSelfAdjoint.one (H →L[ℂ] H))).sub hB, fun x => ?_⟩
  have h2 : (b • (1 : H →L[ℂ] H)) x = (b : ℂ) • x := by simp
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_re_symm, sub_apply, h2, inner_sub_right,
    inner_smul_right, RCLike.re_eq_complex_re, sub_re, Complex.re_ofReal_mul,
    show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x, sub_nonneg]
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h3 := h (((‖x‖⁻¹ : ℝ) : ℂ) • x) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne'])
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, ← mul_assoc, ← sq, inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
  linarith only [h3]

open MeasureTheory

variable [CompleteSpace H] {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- The quadratic form of an average is the average of the quadratic forms. -/
theorem re_inner_integral_apply {F : G → H →L[ℂ] H} (hF : Integrable F μ) (ψ : H) :
    (⟪ψ, (∫ g, F g ∂μ) ψ⟫_ℂ).re = ∫ g, (⟪ψ, F g ψ⟫_ℂ).re ∂μ := by
  let L : (H →L[ℂ] H) →L[ℝ] ℝ :=
    Complex.reCLM ∘L (((innerSL ℂ ψ) ∘L (ContinuousLinearMap.apply ℂ H ψ)).restrictScalars ℝ)
  exact (L.integral_comp_comm hF).symm

/-- An average of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_integral {F : G → H →L[ℂ] H} (hF : ∀ g, IsSelfAdjoint (F g)) :
    IsSelfAdjoint (∫ g, F g ∂μ) := by
  have h := (starL' ℝ : (H →L[ℂ] H) ≃L[ℝ] (H →L[ℂ] H)).integral_comp_comm (μ := μ) F
  refine h.symm.trans ?_
  exact integral_congr_ae (.of_forall fun g => hF g)

/-- An average of self-adjoint operators `F g` is at most `b • 1` as soon as the average of `re ⟪ψ, F g ψ⟫` is at
most `b` for every unit vector `ψ`. -/
theorem integral_le_smul_one {F : G → H →L[ℂ] H} (hF : Integrable F μ) (hsa : ∀ g, IsSelfAdjoint (F g)) {b : ℝ}
    (h : ∀ ψ : H, ‖ψ‖ = 1 → ∫ g, (⟪ψ, F g ψ⟫_ℂ).re ∂μ ≤ b) : ∫ g, F g ∂μ ≤ b • (1 : H →L[ℂ] H) :=
  le_smul_one_of_re_inner_le (isSelfAdjoint_integral hsa) fun ψ hψ =>
    (re_inner_integral_apply hF ψ).trans_le (h ψ hψ)

/-- **Commutator with an average.** If `‖Y * F g - F g * Y‖ ≤ C` for all `g`, then the average of `F` over a
probability space satisfies the same bound. -/
theorem norm_commutator_integral_le [IsProbabilityMeasure μ] {F : G → H →L[ℂ] H} (hF : Integrable F μ)
    (Y : H →L[ℂ] H) {C : ℝ} (hC : ∀ g, ‖Y * F g - F g * Y‖ ≤ C) :
    ‖Y * (∫ g, F g ∂μ) - (∫ g, F g ∂μ) * Y‖ ≤ C := by
  rw [← integral_const_mul_of_integrable hF, ← integral_mul_const_of_integrable hF,
    ← integral_sub (hF.const_mul Y) (hF.mul_const Y)]
  refine (norm_integral_le_of_norm_le_const (.of_forall hC)).trans_eq ?_
  simp

end Average

end Rqc
