import RqcLean.Matrix.Functions.NegativePart
import RqcLean.Matrix.HilbertSchmidt.Projection

/-!
# Smoothing by the resolvent of a generator of positive maps

Let `W` be a self-adjoint nonnegative linear map on matrices of the form `W X = K X + X K - T X`, where `K` is
Hermitian and `T` maps positive semidefinite matrices to positive semidefinite matrices. An example is the Casimir
operator of a unitary group that acts by conjugation. Then the resolvent `(1 + b W)⁻¹`, `b ≥ 0`, maps positive
semidefinite matrices to positive semidefinite matrices. It is a contraction for the Hilbert–Schmidt norm and commutes
with all maps that commute with `W`.

## Main results

* `IsPosGenerator W`: the assumptions on `W`; they hold for sums (`IsPosGenerator.add`), for nonnegative multiples
  (`IsPosGenerator.smul`) and for `T X = 2 ∑ S_p X S_pᴴ` (`IsPosGenerator.of_kraus`);
* **`IsPosGenerator.posSemidef_of_add_smul`**: if `Z + b W Z ⪰ 0`, then `Z ⪰ 0`;
* `hsRe_map_le_sq_of_form_le`: a bound `W ≤ M` for quadratic forms gives `‖W U‖ ≤ M ‖U‖`;
* **`IsPosGenerator.exists_smoothing`**: let `Q` be a projection that commutes with `W`, let `W ≤ M` on its range, and
  let `Y ⪰ 0`. If `‖Q Y‖² > (1 + b M)^(2 m) exp (-Λ) ‖Y‖²`, then there is `Z ⪰ 0`, a power of the resolvent applied to
  `Y`, with `‖Q Y‖² ≤ (1 + b M)^(2 m) ‖Z‖²` and `2 b ⟨Z, W Z⟩ ≤ (exp (Λ / m) - 1) ‖Z‖²`.

**Proof idea.** Positivity: write `Z = P - N` with `P, N ⪰ 0` and `P N = 0`. The trace of `Z + b W Z ⪰ 0` against `N`
is `- tr N² - b ⟨N, W N⟩ - b tr (N T P)`, so `N = 0`. Smoothing: the norms of `Y`, `(1 + b W)⁻¹ Y`, ...,
`(1 + b W)⁻ᵐ Y` decrease in total by at most a factor `exp (-Λ)` for the squares, so one of the `m` steps decreases the
square by at most a factor `exp (-Λ / m)`. After this step the mean of `W` is small.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι]

/-! ## Quadratic forms -/

/-- `‖X + b W X‖² = ‖X‖² + 2 b ⟨X, W X⟩ + b² ‖W X‖²`, for any matrix in place of `W X`. -/
theorem hsRe_add_smul_self (X V : Matrix ι ι ℂ) (b : ℝ) :
    hsRe (X + (b : ℂ) • V) (X + (b : ℂ) • V) = hsRe X X + 2 * b * hsRe X V + b ^ 2 * hsRe V V := by
  have h1 : hsRe (X + (b : ℂ) • V) (X + (b : ℂ) • V) =
      hsRe X X + b * hsRe X V + (b * hsRe V X + b * (b * hsRe V V)) := by
    simp only [hsRe_add_left, hsRe_add_right, hsRe_smul_left, hsRe_smul_right]
  rw [h1, hsRe_symm V X]
  ring

/-- **From a bound for the quadratic form to a bound for the norm.** If `0 ≤ W`, and `⟨U, W U⟩ ≤ M ‖U‖²` holds for `U`
and for `W U`, then `‖W U‖² ≤ M² ‖U‖²`. -/
theorem hsRe_map_le_sq_of_form_le {W : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hs : ∀ X Y, ((W X)ᴴ * Y).trace = (Xᴴ * W Y).trace) (h0 : ∀ X, 0 ≤ hsRe X (W X)) {M : ℝ} (hM : 0 ≤ M)
    {U : Matrix ι ι ℂ} (h1 : hsRe U (W U) ≤ M * hsRe U U)
    (h2 : hsRe (W U) (W (W U)) ≤ M * hsRe (W U) (W U)) : hsRe (W U) (W U) ≤ M ^ 2 * hsRe U U := by
  have hs' : hsRe U (W (W U)) = hsRe (W U) (W U) := (congrArg Complex.re (hs U (W U))).symm
  -- the quadratic form of `W` at `x U - W U`
  have hx : ∀ x : ℝ, 0 ≤ x ^ 2 * hsRe U (W U) - 2 * x * hsRe (W U) (W U) + hsRe (W U) (W (W U)) := fun x => by
    have h := h0 ((x : ℂ) • U - W U)
    rw [map_sub, map_smul, hsRe_sub_left, hsRe_sub_right, hsRe_sub_right, hsRe_smul_left, hsRe_smul_left,
      hsRe_smul_right, hsRe_smul_right, hs'] at h
    linarith only [h]
  rcases hM.eq_or_lt with h | h
  · subst h
    have h3 := hx 1
    rw [zero_mul] at h1 h2
    have h4 : hsRe (W U) (W U) ≤ 0 := by linarith only [h1, h2, h3]
    linarith only [h4]
  · have h3 := hx M
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
    have h5 : M * hsRe (W U) (W U) ≤ M * (M ^ 2 * hsRe U U) := by linarith only [h2, h3, h4]
    exact le_of_mul_le_mul_left h5 h

variable [DecidableEq ι]

/-! ## Generators of positive maps -/

/-- `W` is self-adjoint and nonnegative for the Hilbert–Schmidt pairing, and `W X = K X + X K - T X` with a Hermitian
matrix `K` and a linear map `T` that maps positive semidefinite matrices to positive semidefinite matrices. -/
structure IsPosGenerator (W : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop where
  /-- `W` is self-adjoint for `tr(Xᴴ Y)` -/
  trace_symm : ∀ X Y, ((W X)ᴴ * Y).trace = (Xᴴ * W Y).trace
  /-- the quadratic form of `W` is nonnegative -/
  nonneg : ∀ X, 0 ≤ hsRe X (W X)
  /-- the form of `W` -/
  exists_eq : ∃ (K : Matrix ι ι ℂ) (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ), Kᴴ = K ∧ (∀ X, T Xᴴ = (T X)ᴴ) ∧
    (∀ X, X.PosSemidef → (T X).PosSemidef) ∧ ∀ X, W X = K * X + X * K - T X

namespace IsPosGenerator

variable {W W' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}

theorem zero : IsPosGenerator (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) where
  trace_symm X Y := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero]
  nonneg X := by
    rw [LinearMap.zero_apply, hsRe, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  exists_eq := ⟨0, 0, Matrix.conjTranspose_zero, fun X => by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Matrix.conjTranspose_zero], fun X _ => by
    rw [LinearMap.zero_apply]
    exact PosSemidef.zero, fun X => by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero]⟩

theorem add (h : IsPosGenerator W) (h' : IsPosGenerator W') : IsPosGenerator (W + W') where
  trace_symm X Y := by
    simp only [LinearMap.add_apply, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      h.trace_symm, h'.trace_symm]
  nonneg X := by
    rw [LinearMap.add_apply, hsRe_add_right]
    exact add_nonneg (h.nonneg X) (h'.nonneg X)
  exists_eq := by
    obtain ⟨K, T, hK, hTc, hTp, hW⟩ := h.exists_eq
    obtain ⟨K', T', hK', hTc', hTp', hW'⟩ := h'.exists_eq
    refine ⟨K + K', T + T', by rw [Matrix.conjTranspose_add, hK, hK'], fun X => ?_, fun X hX => ?_, fun X => ?_⟩
    · simp only [LinearMap.add_apply, Matrix.conjTranspose_add, hTc, hTc']
    · rw [LinearMap.add_apply]
      exact (hTp X hX).add (hTp' X hX)
    · simp only [LinearMap.add_apply, hW, hW', Matrix.add_mul, Matrix.mul_add]
      abel

theorem smul (h : IsPosGenerator W) {c : ℝ} (hc : 0 ≤ c) : IsPosGenerator ((c : ℂ) • W) where
  trace_symm X Y := by
    simp only [LinearMap.smul_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      h.trace_symm, Complex.star_def, Complex.conj_ofReal]
  nonneg X := by
    rw [LinearMap.smul_apply, hsRe_smul_right]
    exact mul_nonneg hc (h.nonneg X)
  exists_eq := by
    obtain ⟨K, T, hK, hTc, hTp, hW⟩ := h.exists_eq
    refine ⟨(c : ℂ) • K, (c : ℂ) • T, ?_, fun X => ?_, fun X hX => ?_, fun X => ?_⟩
    · rw [Matrix.conjTranspose_smul, hK, Complex.star_def, Complex.conj_ofReal]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hTc, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal]
    · rw [LinearMap.smul_apply]
      exact (hTp X hX).smul (Complex.zero_le_real.2 hc)
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hW, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul]

/-- A nonnegative self-adjoint map of the form `W X = K X + X K - 2 ∑ S_p X S_pᴴ` with Hermitian `K` is a generator. -/
theorem of_kraus {κ : Type*} [Fintype κ] {K : Matrix ι ι ℂ} (hK : Kᴴ = K) (S : κ → Matrix ι ι ℂ)
    (hW : ∀ X, W X = K * X + X * K - (2 : ℂ) • ∑ p, S p * X * (S p)ᴴ)
    (hs : ∀ X Y, ((W X)ᴴ * Y).trace = (Xᴴ * W Y).trace) (h0 : ∀ X, 0 ≤ hsRe X (W X)) : IsPosGenerator W := by
  let T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun X => (2 : ℂ) • ∑ p, S p * X * (S p)ᴴ
      map_add' := fun X Y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
        rw [smul_comm] }
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  refine ⟨hs, h0, K, T, hK, fun X => ?_, fun X hX => ?_, hW⟩
  · change (2 : ℂ) • ∑ p, S p * Xᴴ * (S p)ᴴ = ((2 : ℂ) • ∑ p, S p * X * (S p)ᴴ)ᴴ
    rw [h2, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · change ((2 : ℂ) • ∑ p, S p * X * (S p)ᴴ).PosSemidef
    rw [h2]
    exact (Matrix.posSemidef_sum _ fun p _ => hX.mul_mul_conjTranspose_same (S p)).smul
      (Complex.zero_le_real.2 zero_le_two)

/-- A generator maps `Xᴴ` to `(W X)ᴴ`. -/
theorem map_conjTranspose (h : IsPosGenerator W) (X : Matrix ι ι ℂ) : W Xᴴ = (W X)ᴴ := by
  obtain ⟨K, T, hK, hTc, -, hW⟩ := h.exists_eq
  rw [hW, hW, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hK, hTc, add_comm (K * Xᴴ)]

/-- `1 + b W` does not decrease the norm. -/
theorem hsRe_le_add_smul (h : IsPosGenerator W) {b : ℝ} (hb : 0 ≤ b) (X : Matrix ι ι ℂ) :
    hsRe X X ≤ hsRe (X + (b : ℂ) • W X) (X + (b : ℂ) • W X) := by
  have h1 := mul_nonneg hb (h.nonneg X)
  have h2 := mul_nonneg (sq_nonneg b) (hsRe_self_nonneg (W X))
  rw [hsRe_add_smul_self]
  linarith only [h1, h2]

/-- `1 + b W` is injective. -/
theorem eq_zero_of_add_smul_eq_zero (h : IsPosGenerator W) {b : ℝ} (hb : 0 ≤ b) {X : Matrix ι ι ℂ}
    (hX : X + (b : ℂ) • W X = 0) : X = 0 := by
  by_contra hne
  have h1 := hsRe_self_pos hne
  have h2 := h.hsRe_le_add_smul hb X
  have h3 : hsRe (0 : Matrix ι ι ℂ) 0 = 0 := by
    rw [hsRe, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  rw [hX, h3] at h2
  exact absurd h1 (not_lt.2 h2)

/-- The negative and the positive part of a Hermitian matrix are orthogonal. -/
theorem _root_.Rqc.matNegPart_mul_matPosPart {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    matNegPart hX * matPosPart hX = 0 := by
  unfold matNegPart matPosPart
  rw [conjDiag_mul_conjDiag hX.eigenvectorUnitary.2]
  have e : (fun i => max (-hX.eigenvalues i) 0 * max (hX.eigenvalues i) 0) = fun _ => (0 : ℝ) := by
    funext i
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_right (neg_nonpos.2 h), zero_mul]
    · rw [max_eq_right h, mul_zero]
  rw [e]
  simp [conjDiag]

/-- **The resolvent of a generator preserves positivity**: if `Z + b W Z ⪰ 0` with `b ≥ 0`, then `Z ⪰ 0`. -/
theorem posSemidef_of_add_smul (h : IsPosGenerator W) {b : ℝ} (hb : 0 ≤ b) {Z : Matrix ι ι ℂ}
    (hY : (Z + (b : ℂ) • W Z).PosSemidef) : Z.PosSemidef := by
  -- `Z` is Hermitian, because `1 + b W` is injective
  have hZ : Z.IsHermitian := by
    have h1 := hY.isHermitian.eq
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h1
    have h2 : (Z - Zᴴ) + (b : ℂ) • W (Z - Zᴴ) = 0 := by
      have h3 : (Z - Zᴴ) + (b : ℂ) • W (Z - Zᴴ) = (Z + (b : ℂ) • W Z) - (Zᴴ + (b : ℂ) • (W Z)ᴴ) := by
        rw [map_sub, h.map_conjTranspose, smul_sub]
        abel
      rw [h3, h1, sub_self]
    exact (sub_eq_zero.1 (h.eq_zero_of_add_smul_eq_zero hb h2)).symm
  obtain ⟨K, T, -, -, hTp, hW⟩ := h.exists_eq
  obtain ⟨P, hPdef⟩ : ∃ P, P = matPosPart hZ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = matNegPart hZ := ⟨_, rfl⟩
  have hP : P.PosSemidef := hPdef ▸ posSemidef_matPosPart hZ
  have hN : N.PosSemidef := hNdef ▸ posSemidef_matNegPart hZ
  have hZe : Z = P - N := by rw [hPdef, hNdef, matPosPart_sub_matNegPart]
  have hNP : N * P = 0 := by rw [hPdef, hNdef, matNegPart_mul_matPosPart]
  have hPN : P * N = 0 := by
    have h1 := congrArg Matrix.conjTranspose hNP
    rwa [Matrix.conjTranspose_mul, hP.isHermitian.eq, hN.isHermitian.eq, Matrix.conjTranspose_zero] at h1
  -- the trace of `Z + b W Z` against `N`
  have h1 := re_trace_mul_nonneg hN hY
  have h2 : (N * Z).trace.re = -hsRe N N := by
    rw [hZe, Matrix.mul_sub, hNP, zero_sub, Matrix.trace_neg, Complex.neg_re, hsRe, hN.isHermitian.eq]
  have h3 : (N * W P).trace = -(N * T P).trace := by
    have h4 : (N * (K * P)).trace = 0 := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hPN, Matrix.mul_zero, Matrix.trace_zero]
    have h5 : N * (P * K) = 0 := by rw [← Matrix.mul_assoc, hNP, Matrix.zero_mul]
    rw [hW, Matrix.mul_sub, Matrix.mul_add, h5, add_zero, Matrix.trace_sub, h4, zero_sub]
  have h6 : (N * W Z).trace.re = -(N * T P).trace.re - hsRe N (W N) := by
    rw [hZe, map_sub, Matrix.mul_sub, Matrix.trace_sub, h3, Complex.sub_re, Complex.neg_re, hsRe, hN.isHermitian.eq]
  have h7 := re_trace_mul_nonneg hN (hTp P hP)
  have h8 := h.nonneg N
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul, h2, h6] at h1
  have h9 : b * (-(N * T P).trace.re - hsRe N (W N)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hb (by linarith only [h7, h8])
  have hN0 : N = 0 := by
    by_contra hne
    have h10 := hsRe_self_pos hne
    linarith only [h1, h9, h10]
  rw [hZe, hN0, sub_zero]
  exact hP

/-- **Smoothing.** Let `W` be a generator, `Q` a projection that commutes with `W`, `W ≤ M` on the range of `Q`, and
`Y ⪰ 0`. If `‖Q Y‖²` is larger than `(1 + b M)^(2 m) exp (-Λ) ‖Y‖²`, then there is a matrix `Z ⪰ 0` with
`‖Q Y‖² ≤ (1 + b M)^(2 m) ‖Z‖²` in which the mean of `2 b W` is at most `exp (Λ / m) - 1`. It is obtained from `Y` by a
power of `(1 + b W)⁻¹`: so for every `Ψ` that commutes with `W`, `‖Ψ Z‖ ≤ ‖Ψ Y‖`, and `Ψ` fixes `Z` if it fixes `Y`. -/
theorem exists_smoothing (h : IsPosGenerator W) {Q : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hQ : IsHSProjection Q)
    (hQW : ∀ X, Q (W X) = W (Q X)) {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hQM : ∀ X, hsRe (Q X) (W (Q X)) ≤ M * hsRe (Q X) (Q X)) {m : ℕ} (hm : 0 < m) {Λ : ℝ} {Y : Matrix ι ι ℂ}
    (hY : Y.PosSemidef)
    (hlt : (1 + b * M) ^ (2 * m) * (Real.exp (-Λ) * hsRe Y Y) < hsRe (Q Y) (Q Y)) :
    ∃ Z : Matrix ι ι ℂ, Z.PosSemidef ∧ hsRe (Q Y) (Q Y) ≤ (1 + b * M) ^ (2 * m) * hsRe Z Z ∧
      2 * b * hsRe Z (W Z) ≤ (Real.exp (Λ / m) - 1) * hsRe Z Z ∧
      ∀ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ X, Ψ (W X) = W (Ψ X)) →
        hsRe (Ψ Z) (Ψ Z) ≤ hsRe (Ψ Y) (Ψ Y) ∧ (Ψ Y = Y → Ψ Z = Z) := by
  -- the resolvent
  obtain ⟨F, hF⟩ : ∃ F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ X, F X + (b : ℂ) • W (F X) = X := by
    let A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := LinearMap.id + (b : ℂ) • W
    have hinj : Function.Injective A :=
      (injective_iff_map_eq_zero A).2 fun X hX => h.eq_zero_of_add_smul_eq_zero hb hX
    let e := LinearEquiv.ofBijective A ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ⟨e.symm.toLinearMap, fun X => e.apply_symm_apply X⟩
  obtain ⟨Z, hZ0, hZs⟩ : ∃ Z : ℕ → Matrix ι ι ℂ, Z 0 = Y ∧ ∀ j, Z (j + 1) = F (Z j) :=
    ⟨fun j => (⇑F)^[j] Y, rfl, fun j => Function.iterate_succ_apply' _ _ _⟩
  have hAZ : ∀ j, Z (j + 1) + (b : ℂ) • W (Z (j + 1)) = Z j := fun j => by rw [hZs, hF]
  have hpsd : ∀ j, (Z j).PosSemidef := fun j => by
    induction j with
    | zero => rw [hZ0]; exact hY
    | succ j ih => exact h.posSemidef_of_add_smul hb (by rw [hAZ]; exact ih)
  -- maps that commute with `W`
  have hΨZ : ∀ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ X, Ψ (W X) = W (Ψ X)) → ∀ j,
      Ψ (Z (j + 1)) + (b : ℂ) • W (Ψ (Z (j + 1))) = Ψ (Z j) := fun Ψ hΨ j => by
    rw [← hΨ, ← map_smul, ← map_add, hAZ]
  have hΨle : ∀ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ X, Ψ (W X) = W (Ψ X)) → ∀ j,
      hsRe (Ψ (Z j)) (Ψ (Z j)) ≤ hsRe (Ψ Y) (Ψ Y) := fun Ψ hΨ j => by
    induction j with
    | zero => rw [hZ0]
    | succ j ih =>
      have h1 := h.hsRe_le_add_smul hb (Ψ (Z (j + 1)))
      rw [hΨZ Ψ hΨ j] at h1
      exact h1.trans ih
  have hΨfix : ∀ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ X, Ψ (W X) = W (Ψ X)) → Ψ Y = Y → ∀ j,
      Ψ (Z j) = Z j := fun Ψ hΨ hY' j => by
    induction j with
    | zero => rw [hZ0, hY']
    | succ j ih =>
      have h1 : (Ψ (Z (j + 1)) - Z (j + 1)) + (b : ℂ) • W (Ψ (Z (j + 1)) - Z (j + 1)) = 0 := by
        have h2 : (Ψ (Z (j + 1)) - Z (j + 1)) + (b : ℂ) • W (Ψ (Z (j + 1)) - Z (j + 1)) =
            (Ψ (Z (j + 1)) + (b : ℂ) • W (Ψ (Z (j + 1)))) - (Z (j + 1) + (b : ℂ) • W (Z (j + 1))) := by
          rw [map_sub, smul_sub]
          abel
        rw [h2, hΨZ Ψ hΨ j, hAZ, ih, sub_self]
      exact sub_eq_zero.1 (h.eq_zero_of_add_smul_eq_zero hb h1)
  -- on the range of `Q` one step costs at most the factor `(1 + b M)²`
  have hbM : 0 ≤ b * M := mul_nonneg hb hM
  have hQstep : ∀ j, hsRe (Q (Z j)) (Q (Z j)) ≤ (1 + b * M) ^ 2 * hsRe (Q (Z (j + 1))) (Q (Z (j + 1))) := fun j => by
    have h1 := hQM (Z (j + 1))
    have h2 := hQM (W (Z (j + 1)))
    rw [hQW] at h2
    have h3 := hsRe_map_le_sq_of_form_le h.trace_symm h.nonneg hM h1 h2
    have h4 := mul_le_mul_of_nonneg_left h1 hb
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg b)
    rw [← hΨZ Q hQW j, hsRe_add_smul_self]
    linarith only [h4, h5]
  have hQle : ∀ j, hsRe (Q Y) (Q Y) ≤ (1 + b * M) ^ (2 * j) * hsRe (Q (Z j)) (Q (Z j)) := fun j => by
    induction j with
    | zero => rw [hZ0, Nat.mul_zero, pow_zero, one_mul]
    | succ j ih =>
      have h1 := mul_le_mul_of_nonneg_left (hQstep j) (pow_nonneg (by linarith only [hbM] : 0 ≤ 1 + b * M) (2 * j))
      refine ih.trans (h1.trans_eq ?_)
      rw [← mul_assoc, ← pow_add, Nat.mul_succ]
  have hQZ : ∀ j, hsRe (Q Y) (Q Y) ≤ (1 + b * M) ^ (2 * j) * hsRe (Z j) (Z j) := fun j =>
    (hQle j).trans (mul_le_mul_of_nonneg_left ((hsRe_proj_self hQ _).le.trans (hsRe_proj_le hQ _))
      (pow_nonneg (by linarith only [hbM]) _))
  -- one of the `m` steps loses at most the factor `exp (-Λ / m)`
  obtain ⟨j, hjm, hj⟩ : ∃ j < m, hsRe (Z j) (Z j) ≤ Real.exp (Λ / m) * hsRe (Z (j + 1)) (Z (j + 1)) := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ j ≤ m, Real.exp (Λ / m) ^ j * hsRe (Z j) (Z j) ≤ hsRe Y Y := fun j => by
      induction j with
      | zero => intro _; rw [hZ0, pow_zero, one_mul]
      | succ j ih =>
        intro hj
        have h2 := mul_le_mul_of_nonneg_left (hcon j hj).le (pow_nonneg (Real.exp_pos (Λ / m)).le j)
        rw [← mul_assoc, ← pow_succ] at h2
        exact h2.trans (ih (Nat.le_of_succ_le hj))
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have h2 : Real.exp (Λ / m) ^ m = Real.exp Λ := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ Λ hm']
    have h3 := h1 m le_rfl
    rw [h2] at h3
    have h4 : hsRe (Z m) (Z m) ≤ Real.exp (-Λ) * hsRe Y Y := by
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-Λ)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h5
    exact absurd ((hQZ m).trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg (by linarith only [hbM]) _)))
      (not_le.2 hlt)
  refine ⟨Z (j + 1), hpsd _, (hQZ (j + 1)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [hbM]) (Nat.mul_le_mul_left 2 hjm)) (hsRe_self_nonneg _)), ?_,
    fun Ψ hΨ => ⟨hΨle Ψ hΨ _, fun hY' => hΨfix Ψ hΨ hY' _⟩⟩
  have h1 := hsRe_add_smul_self (Z (j + 1)) (W (Z (j + 1))) b
  rw [hAZ] at h1
  have h2 := mul_nonneg (sq_nonneg b) (hsRe_self_nonneg (W (Z (j + 1))))
  linarith only [h1, h2, hj]

end IsPosGenerator

end Rqc

end
