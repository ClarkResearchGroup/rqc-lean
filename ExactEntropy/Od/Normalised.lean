import ExactEntropy.Route2.StepVar
import ExactEntropy.Variance.PropA

/-!
# Normalised moments (od plan, row `Normalised`; `od_note.tex` §1)

For a positive definite `X` with eigenvalues `λᵢ` and `xᵢ = d λᵢ / tr X`:

* `m2n X = d · qf X = d tr X² / (tr X)²`       (`m̃₂`),
* `m3n X = d² tr X³ / (tr X)³`                  (`m̃₃`),
* `mhn X = Σᵢ √λᵢ / √(d tr X)`                  (`m̃_{1/2} = (1/d) Σ √xᵢ`, via `Spectral.specSum`).

Contents:
* bridges: `m2n_eq_mt`, `m3n_eq_mt` (`= Pointwise.mt (normEig hX) n`), `mhn_eq_normEig`
  (`= (1/d) Σ √(d · normEig)`), `m2n_walk` (`= Walk.m2 / Walk.Z²`);
* spectral invariance `m2n_spectral`, `m3n_spectral`, `mhn_spectral`, and the swaps
  `m2n_swap` etc. (`f (F Fᴴ) = f (Fᴴ F)`);
* bounds for `X ≻ 0`: `1 ≤ m2n ≤ d`, `m2n² ≤ m3n ≤ d²`, `0 < mhn ≤ 1`;
* regularity: `continuousOn_m2n/m3n/mhn` on `specIn a b` (`0 < a`), `WinReg_m2n/m3n/mhn`;
* the frame (Route2 `Increment`): `Γ = (Mfr F)ᴴ Mfr F`, `a = re tr(Γ C′)`:
  `m2n_step : m2n (Fᴴ(1+C′)F) = d re tr((Γ(1+C′))²)/(1+a)²`,
  `m3n_step : m3n (Fᴴ(1+C′)F) = d² re tr((Γ(1+C′))³)/(1+a)³`,
  `m2n_frame`, `m3n_frame` (the `C′ = 0` case, `m̃_n(ρ) = d^{n−1} tr Γⁿ`), and the centred forms
  `m2n_step_centred`, `m3n_step_centred` in terms of `Mc = C′ − a` and `s = (1+a)⁻¹`
  (the note's `ρ′ = ρ + N/(1+ξ)` expansion); `re_trace_GMGM_nonneg`, `re_trace_GGMGM_nonneg`;
* the one-step map in frame form: `exists_frame` (`Y = F Fᴴ`), `spectral_step_frame`
  (`f (step B u (F Fᴴ)) = f (Fᴴ (1 + cp C u) F)` for spectral `f`, `B Bᴴ = 1 + C`), `P1_frame`.
-/

open Matrix MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace Od

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Definitions -/

/-- `m̃₂(X/tr X) = d tr X²/(tr X)²` -/
def m2n (X : Mat) : ℝ := (d : ℝ) * Route2.qf X

/-- `m̃₃(X/tr X) = d² tr X³/(tr X)³` -/
def m3n (X : Mat) : ℝ := (d : ℝ) ^ 2 * (X * X * X).trace.re / X.trace.re ^ 3

/-- `m̃_{1/2}(X/tr X) = Σ √λᵢ / √(d tr X)` -/
def mhn (X : Mat) : ℝ := Spectral.specSum Real.sqrt X / Real.sqrt ((d : ℝ) * X.trace.re)

theorem m2n_def (X : Mat) : m2n X = (d : ℝ) * (X * X).trace.re / X.trace.re ^ 2 := by
  unfold m2n Route2.qf; ring

/-! ## Eigenvalue forms -/

theorem trace_cube_eq_specSum {X : Mat} (hX : X.IsHermitian) :
    (X * X * X).trace.re = ∑ i, hX.eigenvalues i ^ 3 := by
  have h := Spectral.specSum_pow hX 3
  rw [Spectral.specSum_of_isHermitian hX, pow_three'] at h
  exact h.symm

theorem m2n_eq_mt {X : Mat} (hX : X.IsHermitian) :
    m2n X = Variance.Pointwise.mt (Variance.normEig hX) 2 := by
  rw [m2n_def, Route2.trace_sq_eq_specSum hX, Route2.trace_eq_specSum hX]
  unfold Variance.Pointwise.mt Variance.normEig
  set S := ∑ j, hX.eigenvalues j
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ∀ i, ((d : ℝ) * (hX.eigenvalues i / S)) ^ 2 = (d : ℝ) ^ 2 * (S ^ 2)⁻¹ * hX.eigenvalues i ^ 2 :=
    fun i => by rw [div_eq_mul_inv]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, div_eq_mul_inv]
  field_simp

theorem m3n_eq_mt {X : Mat} (hX : X.IsHermitian) :
    m3n X = Variance.Pointwise.mt (Variance.normEig hX) 3 := by
  unfold m3n
  rw [trace_cube_eq_specSum hX, Route2.trace_eq_specSum hX]
  unfold Variance.Pointwise.mt Variance.normEig
  set S := ∑ j, hX.eigenvalues j
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : ∀ i, ((d : ℝ) * (hX.eigenvalues i / S)) ^ 3 = (d : ℝ) ^ 3 * (S ^ 3)⁻¹ * hX.eigenvalues i ^ 3 :=
    fun i => by rw [div_eq_mul_inv]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, div_eq_mul_inv]
  field_simp

theorem mhn_eq_normEig (hd : 0 < d) {X : Mat} (hX : X.PosDef) :
    mhn X = (1 / (d : ℝ)) * ∑ i, Real.sqrt ((d : ℝ) * Variance.normEig hX.1 i) := by
  unfold mhn Variance.normEig
  rw [Spectral.specSum_of_isHermitian hX.1, Route2.trace_eq_specSum hX.1]
  have hp := hX.eigenvalues_pos
  set S := ∑ j, hX.1.eigenvalues j
  have hS : 0 < S := Finset.sum_pos (fun j _ => hp j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ∀ i, Real.sqrt ((d : ℝ) * (hX.1.eigenvalues i / S))
      = Real.sqrt d / Real.sqrt S * Real.sqrt (hX.1.eigenvalues i) := fun i => by
    rw [Real.sqrt_mul hdr.le, Real.sqrt_div' _ hS.le]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Real.sqrt_mul hdr.le]
  have h1 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdr
  have h2 : 0 < Real.sqrt S := Real.sqrt_pos.2 hS
  have h3 : Real.sqrt (d : ℝ) * Real.sqrt d = d := Real.mul_self_sqrt hdr.le
  field_simp
  rw [Real.sq_sqrt hdr.le]

/-- `m̃₂(X_t) = m̂₂ / Z²` along the walk -/
theorem m2n_walk (B : Mat) (hB : IsUnit B.det) (t : ℕ) (U : Fin t → HaarTwirl.UG d) :
    m2n (Walk.X B t U) = Walk.m2 B t U / Walk.Z B t U ^ 2 := by
  have hX := (Walk.X_posDef B hB t U).1
  rw [m2n_def]
  unfold Walk.m2 Walk.Z
  have h2 := Spectral.specSum_pow hX 2
  have h1 := Spectral.specSum_id hX
  rw [pow_two] at h2
  rw [h2, h1]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

/-! ## Spectral invariance -/

theorem specSum_spectral (f : ℝ → ℝ) : Variance.IsSpectral (Spectral.specSum (d := d) f) := by
  intro Q hQ X
  by_cases hX : X.IsHermitian
  · have hY := (Variance.isHermitian_conj_iff hQ X).mpr hX
    rw [Spectral.specSum_of_isHermitian hX, Spectral.specSum_of_isHermitian hY]
    rw [(hY.eigenvalues_eq_eigenvalues_iff hX).mpr (Variance.charpoly_conj hQ X)]
  · have hY : ¬ (Q * X * Qᴴ).IsHermitian := fun h => hX ((Variance.isHermitian_conj_iff hQ X).mp h)
    simp [Spectral.specSum, hX, hY]

theorem m2n_spectral : Variance.IsSpectral (m2n (d := d)) := by
  intro Q hQ X; unfold m2n; rw [Route2.qf_spectral Q hQ X]

theorem m3n_spectral : Variance.IsSpectral (m3n (d := d)) := by
  intro Q hQ X
  have hQ' : Qᴴ * Q = 1 := by
    have := (mem_unitaryGroup_iff').mp hQ; rwa [Matrix.star_eq_conjTranspose] at this
  unfold m3n
  have e3 : Q * X * Qᴴ * (Q * X * Qᴴ) * (Q * X * Qᴴ) = Q * (X * X * X) * Qᴴ := by
    calc Q * X * Qᴴ * (Q * X * Qᴴ) * (Q * X * Qᴴ)
        = Q * X * (Qᴴ * Q) * X * (Qᴴ * Q) * X * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ']; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e3, Route2.trace_conj_unitary hQ, Route2.trace_conj_unitary hQ]

theorem mhn_spectral : Variance.IsSpectral (mhn (d := d)) := by
  intro Q hQ X
  unfold mhn
  rw [specSum_spectral Real.sqrt Q hQ X, Route2.trace_conj_unitary hQ]

theorem m2n_swap (F : Mat) : m2n (F * Fᴴ) = m2n (Fᴴ * F) := m2n_spectral.swap F
theorem m3n_swap (F : Mat) : m3n (F * Fᴴ) = m3n (Fᴴ * F) := m3n_spectral.swap F
theorem mhn_swap (F : Mat) : mhn (F * Fᴴ) = mhn (Fᴴ * F) := mhn_spectral.swap F

/-! ## Bounds for `X ≻ 0` -/

theorem sq_sum_le_card_mul (f : Fin d → ℝ) : (∑ i, f i) ^ 2 ≤ (d : ℝ) * ∑ i, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith

section bounds

variable (hd : 0 < d) {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef)
include hd hX

private theorem sum_pos' : 0 < ∑ i, hX.1.eigenvalues i :=
  Finset.sum_pos (fun j _ => hX.eigenvalues_pos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

omit hd in
theorem m2n_nonneg : 0 ≤ m2n X :=
  mul_nonneg (Nat.cast_nonneg _) (Route2.qf_nonneg hX.1)

theorem m2n_le : m2n X ≤ d :=
  mul_le_of_le_one_right (Nat.cast_nonneg _) (Route2.qf_le_one hX hd)

theorem one_le_m2n : 1 ≤ m2n X := by
  rw [m2n_def, Route2.trace_sq_eq_specSum hX.1, Route2.trace_eq_specSum hX.1]
  have hS := sum_pos' hd hX
  have h := sq_sum_le_card_mul (fun i => hX.1.eigenvalues i)
  rw [le_div_iff₀ (by positivity), one_mul]
  linarith

theorem m3n_nonneg : 0 ≤ m3n X := by
  unfold m3n
  rw [trace_cube_eq_specSum hX.1, Route2.trace_eq_specSum hX.1]
  have hS := sum_pos' hd hX
  exact div_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => pow_nonneg (hX.eigenvalues_pos i).le 3)) (by positivity)

theorem m2n_sq_le_m3n : m2n X ^ 2 ≤ m3n X := by
  rw [m2n_def]; unfold m3n
  rw [trace_cube_eq_specSum hX.1, Route2.trace_sq_eq_specSum hX.1, Route2.trace_eq_specSum hX.1]
  have hS := sum_pos' hd hX
  set S := ∑ i, hX.1.eigenvalues i
  have hp := hX.eigenvalues_pos
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (hX.1.eigenvalues i))
    (fun i => Real.sqrt (hX.1.eigenvalues i) * hX.1.eigenvalues i)
  have e1 : ∀ i, Real.sqrt (hX.1.eigenvalues i) * (Real.sqrt (hX.1.eigenvalues i) * hX.1.eigenvalues i)
      = hX.1.eigenvalues i ^ 2 := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hp i).le, sq]
  have e2 : ∀ i, Real.sqrt (hX.1.eigenvalues i) ^ 2 = hX.1.eigenvalues i := fun i =>
    Real.sq_sqrt (hp i).le
  have e3 : ∀ i, (Real.sqrt (hX.1.eigenvalues i) * hX.1.eigenvalues i) ^ 2 = hX.1.eigenvalues i ^ 3 :=
    fun i => by rw [mul_pow, e2]; ring
  simp_rw [e1, e2, e3] at cs
  rw [div_pow, le_div_iff₀ (by positivity)]
  have : ((d : ℝ) * ∑ i, hX.1.eigenvalues i ^ 2) ^ 2 / (S ^ 2) ^ 2 * S ^ 3
      = (d : ℝ) ^ 2 * (∑ i, hX.1.eigenvalues i ^ 2) ^ 2 / S := by
    field_simp
  rw [this, div_le_iff₀ hS]
  have := mul_le_mul_of_nonneg_left cs (sq_nonneg (d : ℝ))
  nlinarith

theorem m3n_le : m3n X ≤ (d : ℝ) ^ 2 := by
  unfold m3n
  rw [trace_cube_eq_specSum hX.1, Route2.trace_eq_specSum hX.1]
  have hS := sum_pos' hd hX
  have hp := hX.eigenvalues_pos
  rw [mul_div_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by positivity)]
  have hle : ∀ i, hX.1.eigenvalues i ≤ ∑ j, hX.1.eigenvalues j := fun i =>
    Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
  calc ∑ i, hX.1.eigenvalues i ^ 3
      ≤ ∑ i, (∑ j, hX.1.eigenvalues j) ^ 2 * hX.1.eigenvalues i :=
        Finset.sum_le_sum fun i _ => by
          have h0 := (hp i).le
          have := pow_le_pow_left₀ h0 (hle i) 2
          nlinarith
    _ = (∑ j, hX.1.eigenvalues j) ^ 3 := by rw [← Finset.mul_sum]; ring

theorem mhn_pos : 0 < mhn X := by
  unfold mhn
  rw [Spectral.specSum_of_isHermitian hX.1]
  have hp := hX.eigenvalues_pos
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos (Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (hp i)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩)
    (Real.sqrt_pos.2 (mul_pos hdr (Variance.trace_re_pos hd hX)))

theorem mhn_le_one : mhn X ≤ 1 := by
  unfold mhn
  rw [Spectral.specSum_of_isHermitian hX.1, Route2.trace_eq_specSum hX.1]
  have hp := hX.eigenvalues_pos
  have hS := sum_pos' hd hX
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_one (Real.sqrt_pos.2 (mul_pos hdr hS))]
  have h := sq_sum_le_card_mul (fun i => Real.sqrt (hX.1.eigenvalues i))
  simp_rw [Real.sq_sqrt (hp _).le] at h
  exact Real.le_sqrt_of_sq_le h

end bounds

/-! ## Continuity on spectral windows and `WinReg` -/

theorem continuousOn_m2n {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (m2n (d := d)) (Spectral.specIn a b) :=
  continuousOn_const.mul (Route2.continuousOn_qf ha)

theorem continuous_trace_cube_re : Continuous fun X : Mat => (X * X * X).trace.re :=
  Complex.continuous_re.comp
    (((continuous_id.matrix_mul continuous_id).matrix_mul continuous_id).matrix_trace)

theorem continuous_trace_re' : Continuous fun X : Mat => X.trace.re :=
  Complex.continuous_re.comp continuous_id.matrix_trace

theorem continuousOn_m3n {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (m3n (d := d)) (Spectral.specIn a b) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact (continuous_const (y := m3n (0 : Matrix (Fin 0) (Fin 0) ℂ))).continuousOn.congr
      fun X _ => by rw [Subsingleton.elim X 0]
  refine (continuous_const.mul continuous_trace_cube_re).continuousOn.div
    ((continuous_trace_re'.pow 3).continuousOn) ?_
  intro X hX
  exact pow_ne_zero _ (Variance.trace_re_pos hd (Variance.specIn_posDef ha hX)).ne'

theorem continuousOn_mhn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (mhn (d := d)) (Spectral.specIn a b) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact (continuous_const (y := mhn (0 : Matrix (Fin 0) (Fin 0) ℂ))).continuousOn.congr
      fun X _ => by rw [Subsingleton.elim X 0]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  refine (Spectral.continuousOn_specSum Real.sqrt Real.continuous_sqrt.continuousOn).div
    ((continuous_const.mul continuous_trace_re').sqrt.continuousOn) ?_
  intro X hX
  exact (Real.sqrt_pos.2 (mul_pos hdr
    (Variance.trace_re_pos hd (Variance.specIn_posDef ha hX)))).ne'

theorem WinReg_m2n : Variance.WinReg (m2n (d := d)) := by
  intro a b ha
  refine ⟨continuousOn_m2n ha, d, fun X hX => ?_⟩
  have hP := Variance.specIn_posDef ha hX
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [m2n]
  rw [abs_of_nonneg (m2n_nonneg hP)]; exact m2n_le hd hP

theorem WinReg_m3n : Variance.WinReg (m3n (d := d)) := by
  intro a b ha
  refine ⟨continuousOn_m3n ha, (d : ℝ) ^ 2, fun X hX => ?_⟩
  have hP := Variance.specIn_posDef ha hX
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [m3n]
  rw [abs_of_nonneg (m3n_nonneg hd hP)]; exact m3n_le hd hP

theorem WinReg_mhn : Variance.WinReg (mhn (d := d)) := by
  intro a b ha
  refine ⟨continuousOn_mhn ha, 1, fun X hX => ?_⟩
  have hP := Variance.specIn_posDef ha hX
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [mhn, Spectral.specSum]
  rw [abs_of_nonneg (mhn_pos hd hP).le]; exact mhn_le_one hd hP

/-! ## Trace algebra -/

theorem mul_pow_succ_eq (P Q : Mat) (n : ℕ) : (P * Q) ^ (n + 1) = P * (Q * P) ^ n * Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

theorem trace_pow_mul_comm (P Q : Mat) (n : ℕ) : ((P * Q) ^ n).trace = ((Q * P) ^ n).trace := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_pow_succ_eq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

theorem trace_add_sq (A K : Mat) :
    ((A + K) ^ 2).trace = (A * A).trace + 2 * (A * K).trace + (K * K).trace := by
  rw [sq]
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
  rw [Matrix.trace_mul_comm K A]; ring

theorem trace_add_cube (A K : Mat) :
    ((A + K) ^ 3).trace = (A * A * A).trace + 3 * (A * A * K).trace + 3 * (A * K * K).trace
      + (K * K * K).trace := by
  rw [pow_three']
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add]
  have h1 : (A * K * A).trace = (A * A * K).trace := by
    rw [Matrix.trace_mul_comm (A * K) A, ← Matrix.mul_assoc]
  have h2 : (K * A * A).trace = (A * A * K).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm K (A * A)]
  have h3 : (K * A * K).trace = (A * K * K).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm K (A * K)]
  have h4 : (K * K * A).trace = (A * K * K).trace := by
    rw [Matrix.trace_mul_comm (K * K) A, ← Matrix.mul_assoc]
  rw [h1, h2, h3, h4]; ring

/-! ## The frame -/

section frame

open Route2

variable {F : Matrix (Fin d) (Fin d) ℂ}

/-- `Γ = (Mfr F)ᴴ Mfr F` -/
abbrev Gam (F : Mat) : Mat := (Mfr F)ᴴ * Mfr F

theorem mulc_eq_smul_Gam (hT : 0 < Tr F) : F * Fᴴ = Tr F • Gam F := by
  rw [Gam, Gam_eq hT, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

/-- `tr((Fᴴ A F)ⁿ) = Tⁿ tr((Γ A)ⁿ)` -/
theorem trace_frame_pow (hT : 0 < Tr F) (A : Mat) (n : ℕ) :
    ((Fᴴ * A * F) ^ n).trace = ((Tr F : ℂ)) ^ n * ((Gam F * A) ^ n).trace := by
  rw [Matrix.mul_assoc, trace_pow_mul_comm, Matrix.mul_assoc A F Fᴴ, trace_pow_mul_comm,
    mulc_eq_smul_Gam hT, Matrix.smul_mul, smul_pow, trace_smul, Complex.real_smul,
    Complex.ofReal_pow]

theorem re_trace_frame_pow (hT : 0 < Tr F) (A : Mat) (n : ℕ) :
    ((Fᴴ * A * F) ^ n).trace.re = Tr F ^ n * ((Gam F * A) ^ n).trace.re := by
  rw [trace_frame_pow hT, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- **frame identity for `m̃₂`**: `m̃₂(Fᴴ(1+C′)F) = d re tr((Γ(1+C′))²)/(1+a)²` -/
theorem m2n_step (hT : 0 < Tr F) (C' : Mat) :
    m2n (Fᴴ * (1 + C') * F)
      = (d : ℝ) * ((Gam F * (1 + C')) ^ 2).trace.re / (1 + (Gam F * C').trace.re) ^ 2 := by
  rw [m2n_def, ← sq, re_trace_frame_pow hT, Tr_step hT, mul_pow, mul_left_comm,
    mul_div_mul_left _ _ (pow_ne_zero 2 hT.ne')]

/-- **frame identity for `m̃₃`**: `m̃₃(Fᴴ(1+C′)F) = d² re tr((Γ(1+C′))³)/(1+a)³` -/
theorem m3n_step (hT : 0 < Tr F) (C' : Mat) :
    m3n (Fᴴ * (1 + C') * F)
      = (d : ℝ) ^ 2 * ((Gam F * (1 + C')) ^ 3).trace.re / (1 + (Gam F * C').trace.re) ^ 3 := by
  unfold m3n
  rw [← pow_three', re_trace_frame_pow hT, Tr_step hT, mul_pow, mul_left_comm,
    mul_div_mul_left _ _ (pow_ne_zero 3 hT.ne')]

/-- `m̃₂(ρ) = d tr Γ²` -/
theorem m2n_frame (hT : 0 < Tr F) : m2n (Fᴴ * F) = (d : ℝ) * (Gam F * Gam F).trace.re := by
  have h := m2n_step hT (0 : Mat)
  rw [add_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, trace_zero, Complex.zero_re,
    add_zero, one_pow, div_one, sq] at h
  exact h

/-- `m̃₃(ρ) = d² tr Γ³` -/
theorem m3n_frame (hT : 0 < Tr F) :
    m3n (Fᴴ * F) = (d : ℝ) ^ 2 * (Gam F * Gam F * Gam F).trace.re := by
  have h := m3n_step hT (0 : Mat)
  rw [add_zero, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, trace_zero, Complex.zero_re,
    add_zero, one_pow, div_one, pow_three'] at h
  exact h

/-- `Γ(1+C′) = (1+a)(Γ + s Γ Mc)`, `Mc = C′ − a`, `s = (1+a)⁻¹` -/
theorem Gam_one_add_eq {a : ℝ} (ha : 1 + a ≠ 0) (C' : Mat) :
    Gam F * (1 + C') = (1 + a) • (Gam F + (1 + a)⁻¹ • (Gam F * (C' - a • (1 : Mat)))) := by
  rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_add, Matrix.mul_one]
  module

theorem re_trace_smul (r : ℝ) (A : Mat) : (r • A).trace.re = r * A.trace.re := by
  rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

/-- centred form of `m2n_step` (the note's `tr ρ′² = q + 2ℓ₂/(1+ξ) + tr(ρMρM)/(1+ξ)²`) -/
theorem m2n_step_centred (hT : 0 < Tr F) (C' : Mat) (h1a : 1 + (Gam F * C').trace.re ≠ 0) :
    m2n (Fᴴ * (1 + C') * F)
      = (d : ℝ) * ((Gam F * Gam F).trace.re
          + 2 * (1 + (Gam F * C').trace.re)⁻¹
              * (Gam F * Gam F * (C' - (Gam F * C').trace.re • (1 : Mat))).trace.re
          + ((1 + (Gam F * C').trace.re)⁻¹) ^ 2
              * (Gam F * (C' - (Gam F * C').trace.re • (1 : Mat)) * Gam F
                  * (C' - (Gam F * C').trace.re • (1 : Mat))).trace.re) := by
  set a := (Gam F * C').trace.re
  set Mc := C' - a • (1 : Mat)
  set s := (1 + a)⁻¹
  rw [m2n_step hT, Gam_one_add_eq h1a C', smul_pow, re_trace_smul, trace_add_sq]
  have hpow : (1 + a) ^ 2 ≠ 0 := pow_ne_zero 2 h1a
  have e1 : (Gam F * (s • (Gam F * Mc))).trace.re = s * (Gam F * Gam F * Mc).trace.re := by
    rw [Matrix.mul_smul, re_trace_smul, Matrix.mul_assoc (Gam F) (Gam F) Mc]
  have e2 : (s • (Gam F * Mc) * (s • (Gam F * Mc))).trace.re
      = s ^ 2 * (Gam F * Mc * Gam F * Mc).trace.re := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, re_trace_smul]
    simp only [Matrix.mul_assoc]; ring
  have e0 : ((Gam F * Gam F).trace + 2 * (Gam F * (s • (Gam F * Mc))).trace
      + (s • (Gam F * Mc) * (s • (Gam F * Mc))).trace).re
      = (Gam F * Gam F).trace.re + 2 * (Gam F * (s • (Gam F * Mc))).trace.re
        + (s • (Gam F * Mc) * (s • (Gam F * Mc))).trace.re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [e0, e1, e2, show (1 + (Gam F * C').trace.re) = 1 + a from rfl]
  field_simp

/-- centred form of `m3n_step` (the note's
`tr ρ′³ = tr ρ³ + 3ℓ/(1+ξ) + 3tr(ρN²)/(1+ξ)² + tr N³/(1+ξ)³`) -/
theorem m3n_step_centred (hT : 0 < Tr F) (C' : Mat) (h1a : 1 + (Gam F * C').trace.re ≠ 0) :
    m3n (Fᴴ * (1 + C') * F)
      = (d : ℝ) ^ 2 * ((Gam F * Gam F * Gam F).trace.re
          + 3 * (1 + (Gam F * C').trace.re)⁻¹
              * (Gam F * Gam F * Gam F * (C' - (Gam F * C').trace.re • (1 : Mat))).trace.re
          + 3 * ((1 + (Gam F * C').trace.re)⁻¹) ^ 2
              * (Gam F * Gam F * (C' - (Gam F * C').trace.re • (1 : Mat)) * Gam F
                  * (C' - (Gam F * C').trace.re • (1 : Mat))).trace.re
          + ((1 + (Gam F * C').trace.re)⁻¹) ^ 3
              * (Gam F * (C' - (Gam F * C').trace.re • (1 : Mat)) * Gam F
                  * (C' - (Gam F * C').trace.re • (1 : Mat)) * Gam F
                  * (C' - (Gam F * C').trace.re • (1 : Mat))).trace.re) := by
  set a := (Gam F * C').trace.re
  set Mc := C' - a • (1 : Mat)
  set s := (1 + a)⁻¹
  rw [m3n_step hT, Gam_one_add_eq h1a C', smul_pow, re_trace_smul, trace_add_cube]
  have e1 : (Gam F * Gam F * (s • (Gam F * Mc))).trace.re
      = s * (Gam F * Gam F * Gam F * Mc).trace.re := by
    rw [Matrix.mul_smul, re_trace_smul]; simp only [Matrix.mul_assoc]
  have e2 : (Gam F * (s • (Gam F * Mc)) * (s • (Gam F * Mc))).trace.re
      = s ^ 2 * (Gam F * Gam F * Mc * Gam F * Mc).trace.re := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, re_trace_smul]
    simp only [Matrix.mul_assoc]; ring
  have e3 : (s • (Gam F * Mc) * (s • (Gam F * Mc)) * (s • (Gam F * Mc))).trace.re
      = s ^ 3 * (Gam F * Mc * Gam F * Mc * Gam F * Mc).trace.re := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, re_trace_smul]
    simp only [Matrix.mul_assoc]; ring
  have e0 : ((Gam F * Gam F * Gam F).trace + 3 * (Gam F * Gam F * (s • (Gam F * Mc))).trace
      + 3 * (Gam F * (s • (Gam F * Mc)) * (s • (Gam F * Mc))).trace
      + (s • (Gam F * Mc) * (s • (Gam F * Mc)) * (s • (Gam F * Mc))).trace).re
      = (Gam F * Gam F * Gam F).trace.re + 3 * (Gam F * Gam F * (s • (Gam F * Mc))).trace.re
        + 3 * (Gam F * (s • (Gam F * Mc)) * (s • (Gam F * Mc))).trace.re
        + (s • (Gam F * Mc) * (s • (Gam F * Mc)) * (s • (Gam F * Mc))).trace.re := by
    simp [Complex.add_re, Complex.mul_re]
  rw [e0, e1, e2, e3, show (1 + (Gam F * C').trace.re) = 1 + a from rfl]
  have hpow : (1 + a) ^ 3 ≠ 0 := pow_ne_zero 3 h1a
  field_simp

end frame

/-! ## Positivity of the quadratic traces -/

/-- `re tr(Γ Mc Γ Mc) ≥ 0` for `Γ = Kᴴ K`, `Mc` Hermitian -/
theorem re_trace_GMGM_nonneg (K : Mat) {Mc : Mat} (hM : Mc.IsHermitian) :
    0 ≤ (Kᴴ * K * Mc * (Kᴴ * K) * Mc).trace.re := by
  set N := K * Mc * Kᴴ
  have hN : Nᴴ = N := by
    simp only [N, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  have e : (Kᴴ * K * Mc * (Kᴴ * K) * Mc).trace = (Nᴴ * N).trace := by
    rw [hN]
    rw [show Kᴴ * K * Mc * (Kᴴ * K) * Mc = Kᴴ * (K * Mc * Kᴴ * K * Mc) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [N, Matrix.mul_assoc]
  rw [e, Variance.trace_conjTranspose_mul_self_eq, Complex.ofReal_re]
  exact Walk.frobSq_nonneg _

/-- `re tr(Γ² Mc Γ Mc) ≥ 0` for `Γ = Kᴴ K`, `Mc` Hermitian (`= ‖K Mc Γ‖₂²`) -/
theorem re_trace_GGMGM_nonneg (K : Mat) {Mc : Mat} (hM : Mc.IsHermitian) :
    0 ≤ (Kᴴ * K * (Kᴴ * K) * Mc * (Kᴴ * K) * Mc).trace.re := by
  set P := K * Mc * (Kᴴ * K)
  have e : (Kᴴ * K * (Kᴴ * K) * Mc * (Kᴴ * K) * Mc).trace = (Pᴴ * P).trace := by
    have hP : Pᴴ = Kᴴ * K * Mc * Kᴴ := by
      simp only [P, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
    rw [hP]
    rw [show Kᴴ * K * (Kᴴ * K) * Mc * (Kᴴ * K) * Mc
        = (Kᴴ * K) * (Kᴴ * K * Mc * (Kᴴ * K) * Mc) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [P, Matrix.mul_assoc]
  rw [e, Variance.trace_conjTranspose_mul_self_eq, Complex.ofReal_re]
  exact Walk.frobSq_nonneg _

/-! ## The one-step map in frame form -/

theorem exists_frame {Y : Mat} (hY : Y.PosDef) : ∃ F : Mat, IsUnit F.det ∧ Y = F * Fᴴ := by
  obtain ⟨G, hG, hu⟩ := Variance.exists_factor_of_posDef hY
  exact ⟨G, hu, hG⟩

/-- for spectral `f` and `B Bᴴ = 1 + C`: `f (step B u (F Fᴴ)) = f (Fᴴ (1 + C′) F)`,
`C′ = cp C u = u C uᴴ` -/
theorem spectral_step_frame {f : Mat → ℝ} (hf : Variance.IsSpectral f) {B C : Mat}
    (hBB : B * Bᴴ = 1 + C) (F : Mat) (u : HaarTwirl.UG d) :
    f (HaarTwirl.step B u (F * Fᴴ)) = f (Fᴴ * (1 + Route2.cp C u) * F) := by
  set J := Fᴴ * (u : Mat) * B
  have h1 : HaarTwirl.step B u (F * Fᴴ) = Jᴴ * J := by
    rw [Variance.step_eq]
    simp only [J, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc]
  have h2 : J * Jᴴ = Fᴴ * (1 + Route2.cp C u) * F := by
    rw [Route2.cp_eq_Cu, ← Route2.unitary_one_add, ← hBB]
    simp only [J, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [h1, ← hf.swap, h2]

theorem P1_frame {f : Mat → ℝ} (hf : Variance.IsSpectral f) {B C : Mat}
    (hBB : B * Bᴴ = 1 + C) (F : Mat) :
    Variance.P1 B f (F * Fᴴ) = ∫ u, f (Fᴴ * (1 + Route2.cp C u) * F) ∂HaarTwirl.haarU := by
  unfold Variance.P1
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => spectral_step_frame hf hBB F u)

end Od

#print axioms Od.m2n_eq_mt
#print axioms Od.m3n_eq_mt
#print axioms Od.mhn_eq_normEig
#print axioms Od.m2n_walk
#print axioms Od.m2n_sq_le_m3n
#print axioms Od.mhn_le_one
#print axioms Od.WinReg_m2n
#print axioms Od.WinReg_m3n
#print axioms Od.WinReg_mhn
#print axioms Od.m2n_step
#print axioms Od.m3n_step
#print axioms Od.m2n_step_centred
#print axioms Od.m3n_step_centred
#print axioms Od.re_trace_GGMGM_nonneg
#print axioms Od.P1_frame
#print axioms Od.m3n_frame
#print axioms Od.re_trace_GMGM_nonneg
#print axioms Od.mhn_spectral
#print axioms Od.one_le_m2n
#print axioms Od.m3n_le
