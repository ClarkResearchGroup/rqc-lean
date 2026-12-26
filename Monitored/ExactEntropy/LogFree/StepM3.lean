import ExactEntropy.LogFree.StepTools
import RqcLean.Matrix.HilbertSchmidt.Norm
import RqcLean.Spectral.PowerSums

/-!
# LogFree/StepM3: the moments `m̃₃` and `m̃₂` along the walk (`od_note.tex` Lemma M3, Thm mom (a), (b))

Conventions as in `LogFree/StepTools` (`C′ = cj u C`, `k = re tr C²/(d²−1)`, `κ = d k`, frame `Γ = Gam F`).

* `cubic_pathwise`: `|tr(ΓMΓMΓM)| ≤ c tr(Γ²MΓM)` for `Γ = KᴴK`, `−c ⪯ M ⪯ c`
  (`ΓMΓMΓ = PPᴴ`, `P = ΓMKᴴ`); with `M = C′ − a`, `c = 2ε` this is the note's `|tr N³| ≤ 2ε tr(ρN²)`;
* `m3_scalar`, `m3n_path_le`: the pathwise bound (only degree-2 twirl integrands remain);
* **`P1_m3n_le`**: `P1 B m3n Y ≤ m3n Y (1 + b₁(ε,d) κ/d) + c_q κ m2n Y`;
* `two_mul_int_m2n_le`: `2 s E m̃₂ ≤ E m̃₃ + s²` for every `s`, from `m̃₂² ≤ m̃₃`; so a bound `E m̃₃ ≤ L a²` with `L ≥ 1` gives
  `E m̃₂ ≤ L a` (`le_of_two_mul_le`), and the recursion for `E m̃₃` closes without a recursion for `E m̃₂` (`iter_sq`);
* **`Em3n_le_prod`**: `E m̃₃(X_t) ≤ λ₃^t (1 + c_q τ/2)²`, `λ₃ = 1 + b₁κ/d`;
* **`Em3n_le`**: `E m̃₃(X_t) ≤ e^{6.65 τ/d} (1 + 1.6285 τ)²`;
* **`Em2n_le`**: `E m̃₂(X_t) ≤ e^{6.65 τ/d} (1 + 1.6285 τ)`.
-/

open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace LogFree

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

open ThetaFree

/-! ## Pathwise facts -/

section pathwise

/-- **pathwise cubic bound**: for `Γ = KᴴK` and Hermitian `M` with `−c ⪯ M ⪯ c`,
`|re tr(ΓMΓMΓM)| ≤ c re tr(Γ²MΓM)` -/
theorem cubic_pathwise (K : Mat) {M : Mat} (hM : M.IsHermitian) {c : ℝ}
    (hlo : (M + c • (1 : Mat)).PosSemidef) (hhi : (c • (1 : Mat) - M).PosSemidef) :
    |(Kᴴ * K * M * (Kᴴ * K) * M * (Kᴴ * K) * M).trace.re|
      ≤ c * (Kᴴ * K * (Kᴴ * K) * M * (Kᴴ * K) * M).trace.re := by
  set P := Kᴴ * K * M * Kᴴ with hP
  have hPP : P * Pᴴ = Kᴴ * K * M * (Kᴴ * K) * M * (Kᴴ * K) := by
    simp only [hP, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  have e1 : Kᴴ * K * M * (Kᴴ * K) * M * (Kᴴ * K) * M = P * Pᴴ * M := by rw [hPP]
  have e2 : (Kᴴ * K * (Kᴴ * K) * M * (Kᴴ * K) * M).trace = (P * Pᴴ).trace := by
    rw [hPP, show Kᴴ * K * (Kᴴ * K) * M * (Kᴴ * K) * M = (Kᴴ * K) * ((Kᴴ * K) * M * (Kᴴ * K) * M) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  rw [e1, e2]
  have h := Rqc.abs_re_trace_mul_le_of_bounds hlo hhi (posSemidef_self_mul_conjTranspose P)
  rwa [Matrix.trace_mul_comm _ (P * Pᴴ)] at h

theorem re_trace_quad3 (Γ X : Mat) (a : ℝ) :
    (Γ * Γ * (X - a • (1 : Mat)) * Γ * (X - a • (1 : Mat))).trace.re
      = (Γ * Γ * X * Γ * X).trace.re - 2 * a * (Γ * Γ * Γ * X).trace.re
        + a ^ 2 * (Γ * Γ * Γ).trace.re := by
  have e : Γ * Γ * (X - a • (1 : Mat)) * Γ * (X - a • (1 : Mat))
      = Γ * Γ * X * Γ * X - a • (Γ * Γ * X * Γ) - a • (Γ * Γ * Γ * X) + (a ^ 2) • (Γ * Γ * Γ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    module
  have e2 : (Γ * Γ * X * Γ).trace = (Γ * Γ * Γ * X).trace := by
    rw [Matrix.trace_mul_comm (Γ * Γ * X) Γ]; simp only [Matrix.mul_assoc]
  rw [e, trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re]
  simp only [trace_smul, Complex.real_smul, Complex.re_ofReal_mul, e2]
  ring

/-- the scalar core of Lemma M3 (pathwise) -/
theorem m3_scalar {c3 a l Q T ε : ℝ} (ha : |a| ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hl : |l| ≤ 2 * ε * c3) (hQ : 0 ≤ Q) (hT : |T| ≤ 2 * ε * Q) :
    c3 + 3 * (1 + a)⁻¹ * l + 3 * ((1 + a)⁻¹) ^ 2 * Q + ((1 + a)⁻¹) ^ 3 * T
      ≤ c3 + 3 * l - 3 * a * l + 6 * ε * c3 * a ^ 2 / (1 - ε) + cq ε * Q := by
  have ha' := abs_le.mp ha
  have h1e : 0 < 1 - ε := by linarith
  have h1a : 0 < 1 + a := by linarith
  set s := (1 + a)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.mpr h1a
  have hs1 : s ≤ 1 / (1 - ε) := by
    rw [hs, ← one_div]; exact one_div_le_one_div_of_le h1e (by linarith)
  have hsa : s = 1 - a + a ^ 2 * s := by
    rw [hs]; field_simp; ring
  have hsq : s ^ 2 ≤ (1 / (1 - ε)) ^ 2 := pow_le_pow_left₀ hs0.le hs1 2
  have hcu : s ^ 3 ≤ (1 / (1 - ε)) ^ 3 := pow_le_pow_left₀ hs0.le hs1 3
  have hl' : s * l ≤ 2 * ε * c3 / (1 - ε) := by
    calc s * l ≤ s * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) hs0.le
      _ ≤ (1 / (1 - ε)) * (2 * ε * c3) := mul_le_mul hs1 hl (abs_nonneg l) (by positivity)
      _ = 2 * ε * c3 / (1 - ε) := by ring
  have hlin : 3 * s * l = 3 * l - 3 * a * l + 3 * a ^ 2 * (s * l) := by
    conv_lhs => rw [hsa]
    ring
  have h3 : 3 * a ^ 2 * (s * l) ≤ 3 * a ^ 2 * (2 * ε * c3 / (1 - ε)) :=
    mul_le_mul_of_nonneg_left hl' (by positivity)
  have hTs : s ^ 3 * T ≤ (1 / (1 - ε)) ^ 3 * (2 * ε * Q) :=
    calc s ^ 3 * T ≤ s ^ 3 * |T| := mul_le_mul_of_nonneg_left (le_abs_self T) (by positivity)
      _ ≤ (1 / (1 - ε)) ^ 3 * (2 * ε * Q) :=
          mul_le_mul hcu hT (abs_nonneg T) (by positivity)
  have hQs : 3 * s ^ 2 * Q ≤ 3 * (1 / (1 - ε)) ^ 2 * Q := by
    have := mul_le_mul_of_nonneg_right hsq hQ; linarith
  have hcq : cq ε * Q = 3 * (1 / (1 - ε)) ^ 2 * Q + (1 / (1 - ε)) ^ 3 * (2 * ε * Q) := by
    unfold cq; field_simp
  have e : 3 * a ^ 2 * (2 * ε * c3 / (1 - ε)) = 6 * ε * c3 * a ^ 2 / (1 - ε) := by ring
  linarith

variable {F : Matrix (Fin d) (Fin d) ℂ}

theorem Gam_cube_psd (F : Mat) : (Gam F * Gam F * Gam F).PosSemidef := by
  have h := (Gam_psd F).conjTranspose_mul_mul_same (Gam F)
  rwa [Gam_herm F] at h

/-- pathwise bound of Lemma M3 in the frame -/
theorem m3n_path_le (hT : 0 < Tr F) {C' : Mat} (hC' : C'.IsHermitian) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (hlo : (C' + ε • (1 : Mat)).PosSemidef) (hhi : (ε • (1 : Mat) - C').PosSemidef) :
    m3n (Fᴴ * (1 + C') * F)
      ≤ (d : ℝ) ^ 2 * ((Gam F * Gam F * Gam F).trace.re + 3 * (Gam F * Gam F * Gam F * C').trace.re
          - 3 * (Gam F * C').trace.re * (Gam F * Gam F * Gam F).trace.re
          - 3 * ((Gam F * C').trace.re * (Gam F * Gam F * Gam F * C').trace.re)
          + 3 * (Gam F * C').trace.re ^ 2 * (Gam F * Gam F * Gam F).trace.re
          + 6 * ε * (Gam F * Gam F * Gam F).trace.re * (Gam F * C').trace.re ^ 2 / (1 - ε)
          + cq ε * ((Gam F * Gam F * C' * Gam F * C').trace.re
              - 2 * ((Gam F * C').trace.re * (Gam F * Gam F * Gam F * C').trace.re)
              + (Gam F * C').trace.re ^ 2 * (Gam F * Gam F * Gam F).trace.re)) := by
  have ha : |(Gam F * C').trace.re| ≤ ε := abs_a_le hT hlo hhi
  have ha' := abs_le.mp ha
  have h1a : 1 + (Gam F * C').trace.re ≠ 0 := by intro h; linarith
  rw [m3n_step_centred hT C' h1a]
  set a := (Gam F * C').trace.re with hadef
  set c3 := (Gam F * Gam F * Gam F).trace.re with hc3
  have hc30 : 0 ≤ c3 := (Complex.nonneg_iff.mp (Gam_cube_psd F).trace_nonneg).1
  have hL : |(Gam F * Gam F * Gam F * C').trace.re| ≤ ε * c3 :=
    by have h := Rqc.abs_re_trace_mul_le_of_bounds hlo hhi (Gam_cube_psd F)
       rwa [Matrix.trace_mul_comm C' (Gam F * Gam F * Gam F)] at h
  have hl : |(Gam F * Gam F * Gam F * (C' - a • (1 : Mat))).trace.re| ≤ 2 * ε * c3 := by
    rw [re_trace_lin]
    have := abs_sub (Gam F * Gam F * Gam F * C').trace.re (a * c3)
    rw [abs_mul, abs_of_nonneg hc30] at this
    have := mul_le_mul_of_nonneg_right ha hc30
    linarith
  have hMc : (C' - a • (1 : Mat)).IsHermitian := by
    have := herm_shift C' hC' a
    simpa [Complex.coe_smul] using this
  have hQ : 0 ≤ (Gam F * Gam F * (C' - a • (1 : Mat)) * Gam F * (C' - a • (1 : Mat))).trace.re :=
    re_trace_GGMGM_nonneg (Mfr F) hMc
  have hMlo : ((C' - a • (1 : Mat)) + (2 * ε) • (1 : Mat)).PosSemidef := by
    have e : (C' - a • (1 : Mat)) + (2 * ε) • (1 : Mat) = (C' + ε • (1 : Mat)) + (ε - a) • (1 : Mat) := by
      module
    rw [e]; exact hlo.add (PosSemidef.one.smul (by linarith))
  have hMhi : ((2 * ε) • (1 : Mat) - (C' - a • (1 : Mat))).PosSemidef := by
    have e : (2 * ε) • (1 : Mat) - (C' - a • (1 : Mat)) = (ε • (1 : Mat) - C') + (ε + a) • (1 : Mat) := by
      module
    rw [e]; exact hhi.add (PosSemidef.one.smul (by linarith))
  have hT3 := cubic_pathwise (Mfr F) hMc hMlo hMhi
  have hsc := m3_scalar ha hε0 hε1 hl hQ hT3
  rw [re_trace_lin, re_trace_quad3] at hsc
  rw [re_trace_lin, re_trace_quad3]
  rw [← hc3] at hsc ⊢
  exact mul_le_mul_of_nonneg_left (by linear_combination hsc) (by positivity)

end pathwise

/-! ## Lemma M3 (one step) -/

section onestep

/-- the final real inequality of Lemma M3 -/
theorem m3_final {d q c3 c4 k v cq b1 : ℝ} (hd : 0 < d) (hq1 : q ≤ 1) (hc3 : 0 ≤ c3)
    (hc4 : 0 ≤ c4) (hk : 0 ≤ k) (hv : 0 ≤ v) (hcq : 0 ≤ cq) (hb : 3 + v + cq ≤ b1) :
    d ^ 2 * c3 + 3 * d ^ 2 * 0 + (-3 * d ^ 2 * c3) * 0
      + (-3 * d ^ 2 - 2 * d ^ 2 * cq) * (k * (c4 - 1 * c3 / d))
      + (3 * d ^ 2 * c3 + d ^ 2 * c3 * v + d ^ 2 * cq * c3) * (k * (q - 1 / d))
      + (d ^ 2 * cq) * (k * (q * 1 - c3 / d))
      ≤ d ^ 2 * c3 * (1 + b1 * (d * k) / d) + cq * (d * k) * (d * q) := by
  have e : d ^ 2 * c3 + 3 * d ^ 2 * 0 + (-3 * d ^ 2 * c3) * 0
      + (-3 * d ^ 2 - 2 * d ^ 2 * cq) * (k * (c4 - 1 * c3 / d))
      + (3 * d ^ 2 * c3 + d ^ 2 * c3 * v + d ^ 2 * cq * c3) * (k * (q - 1 / d))
      + (d ^ 2 * cq) * (k * (q * 1 - c3 / d))
      - (d ^ 2 * c3 * (1 + b1 * (d * k) / d) + cq * (d * k) * (d * q))
      = -(d ^ 2 * k) * ((3 + 2 * cq) * c4) + (d ^ 2 * k * c3) * ((3 + cq) * (q - 1))
        + (d ^ 2 * k * c3 * v) * (q - 1 / d - 1) + (d ^ 2 * k * c3) * (3 + v + cq - b1) := by
    field_simp; ring
  have hdi : 0 < 1 / d := by positivity
  have t1 : -(d ^ 2 * k) * ((3 + 2 * cq) * c4) ≤ 0 := by
    have : 0 ≤ (d ^ 2 * k) * ((3 + 2 * cq) * c4) := by positivity
    linarith
  have t2 : (d ^ 2 * k * c3) * ((3 + cq) * (q - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have t3 : (d ^ 2 * k * c3 * v) * (q - 1 / d - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have t4 : (d ^ 2 * k * c3) * (3 + v + cq - b1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

theorem cq_nonneg {ε : ℝ} (hε1 : ε < 1) (hε0 : 0 ≤ ε) : 0 ≤ cq ε := by
  unfold cq; have : 0 < 1 - ε := by linarith
  positivity

theorem b1_ge {ε d : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hd : 0 < d) :
    3 + 6 * ε / (1 - ε) + cq ε ≤ b1fn ε d := by
  unfold b1fn
  have hcq := cq_nonneg hε1 hε0
  have e : 3 * (1 + 2 * ε / (1 - ε)) = 3 + 6 * ε / (1 - ε) := by ring
  rw [e]
  have : 0 ≤ cq ε * (1 / d) := mul_nonneg hcq (by positivity)
  nlinarith

theorem b1_nonneg {ε d : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hd : 0 < d) : 0 ≤ b1fn ε d := by
  have h := b1_ge hε0 hε1 hd
  have : 0 ≤ 6 * ε / (1 - ε) := div_nonneg (by linarith) (by linarith)
  have := cq_nonneg hε1 hε0
  linarith

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

/-- **Lemma M3**: `P m̃₃ (Y) ≤ m̃₃(Y)(1 + b₁(ε,d) κ/d) + c_q κ m̃₂(Y)`, `κ = d tr C²/(d²−1)` -/
theorem P1_m3n_le (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hC : C.IsHermitian) (hC0 : C.trace = 0)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) {Y : Mat} (hY : Y.PosDef) :
    Variance.P1 B m3n Y
      ≤ m3n Y * (1 + b1fn ε d * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d)
        + cq ε * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) * m2n Y := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  obtain ⟨F, hF, rfl⟩ := exists_frame hY
  have hT : 0 < Tr F := Tr_pos hd0 hF
  have hq1 := re_trace_Gam_sq_le_one hd0 hF hY
  have hint := integrable_frame WinReg_m3n m3n_spectral hBB hB (C := C) hY
  rw [P1_frame m3n_spectral hBB F, m3n_swap F, m3n_frame hT, m2n_swap F, m2n_frame hT]
  have hΓ := Gam_isHermitian F
  have hΓ2 : (Gam F * Gam F).IsHermitian := (Gam_sq_psd F).1
  have hΓ3 : (Gam F * Gam F * Gam F).IsHermitian := (Gam_cube_psd F).1
  have hc30 : 0 ≤ (Gam F * Gam F * Gam F).trace.re :=
    (Complex.nonneg_iff.mp (Gam_cube_psd F).trace_nonneg).1
  have htr := re_trace_Gam hT
  set Γ := Gam F with hΓdef
  set q := (Γ * Γ).trace.re with hqdef
  set c3 := (Γ * Γ * Γ).trace.re with hc3def
  set k := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hkdef
  have hc4 : 0 ≤ (Γ * (Γ * Γ * Γ)).trace.re := by
    have e : Γ * (Γ * Γ * Γ) = (Γ * Γ) * (Γ * Γ) := by simp only [Matrix.mul_assoc]
    rw [e]; exact trace_herm_sq_re_nonneg _ hΓ2
  have hk : 0 ≤ k := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC.eq] at h
    have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [hkdef, h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
  set v := 6 * ε / (1 - ε) with hv
  have hv0 : 0 ≤ v := by positivity
  have hcq := cq_nonneg hε1 hε0
  -- the pathwise bound as a combination of five twirl integrands
  have hpt : ∀ u, m3n (Fᴴ * (1 + cj u C) * F)
      ≤ (d ^ 2 * c3) + (3 * d ^ 2) * reTrCp (Γ * Γ * Γ) C u + (-3 * d ^ 2 * c3) * reTrCp Γ C u
        + (-3 * d ^ 2 - 2 * d ^ 2 * cq ε) * (reTrCp Γ C u * reTrCp (Γ * Γ * Γ) C u)
        + (3 * d ^ 2 * c3 + d ^ 2 * c3 * v + d ^ 2 * cq ε * c3) * (reTrCp Γ C u ^ 2)
        + (d ^ 2 * cq ε) * reTrCpCp (Γ * Γ) Γ C u := by
    intro u
    refine (m3n_path_le hT (isHermitian_cj hC u) hε0 hε1 (cj_lo hlo u) (cj_hi hhi u)).trans
      (le_of_eq ?_)
    unfold reTrCpCp reTrCp
    rw [hv]
    field_simp
    ring
  have i1 : Integrable (fun u => reTrCp (Γ * Γ * Γ) C u) haarU :=
    integrable_haarU_of_continuous _ (continuous_reTrCp _ _)
  have i2 : Integrable (fun u => reTrCp Γ C u) haarU := integrable_haarU_of_continuous _ (continuous_reTrCp _ _)
  have i3 : Integrable (fun u => reTrCp Γ C u * reTrCp (Γ * Γ * Γ) C u) haarU :=
    integrable_haarU_of_continuous _ ((continuous_reTrCp _ _).mul (continuous_reTrCp _ _))
  have i4 : Integrable (fun u => reTrCp Γ C u ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_reTrCp _ _).pow 2)
  have i5 : Integrable (fun u => reTrCpCp (Γ * Γ) Γ C u) haarU :=
    integrable_haarU_of_continuous _ (continuous_reTrCpCp _ _ _)
  have hmono := integral_mono hint (integrable_comb5 i1 i2 i3 i4 i5 _ _ _ _ _ _) hpt
  rw [int_comb5 i1 i2 i3 i4 i5] at hmono
  rw [int_reTrCp_zero _ _ hd0 hC0, int_reTrCp_zero _ _ hd0 hC0, int_reTrCp_mul _ _ _ hd hΓ hΓ3 hC hC0,
    int_reTrCp_sq _ _ hd hΓ hC hC0, int_reTrCpCp_mul _ _ _ hd hΓ2 hΓ hC hC0, htr] at hmono
  rw [← hkdef, ← hqdef, ← hc3def] at hmono
  have hfin := m3_final (b1 := b1fn ε d) hdR hq1 hc30 hc4 hk hv0 hcq (b1_ge hε0 hε1 hdR)
  have e1 : (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) = d * k := by rw [hkdef]; ring
  rw [e1]
  have e3 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  rw [e3] at hmono
  linarith

end onestep

/-! ## The walk -/

section walk

/-- if `2 s w ≤ u + s²` for every `s`, then `u ≤ L a²` with `L ≥ 1`, `a > 0` gives `w ≤ L a` (take `s = L a`) -/
theorem le_of_two_mul_le {u w L a : ℝ} (hL : 1 ≤ L) (ha : 0 < a) (hw : ∀ s : ℝ, 2 * s * w ≤ u + s ^ 2)
    (hu : u ≤ L * a ^ 2) : w ≤ L * a := by
  have hL0 : 0 < L := by linarith
  have h1 : L * a ^ 2 ≤ L ^ 2 * a ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hL]) (sq_nonneg a)
  have h2 : 2 * (L * a) * w ≤ 2 * (L * a) * (L * a) := by nlinarith only [hw (L * a), hu, h1]
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- `u (k+1) ≤ λ u k + c w k` with `2 s w k ≤ u k + s²` for every `s` -/
theorem iter_sq {u w : ℕ → ℝ} {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) (h0 : u 0 ≤ 1)
    (hw : ∀ (k : ℕ) (s : ℝ), 2 * s * w k ≤ u k + s ^ 2) (hs : ∀ k, u (k + 1) ≤ lam * u k + c * w k) (t : ℕ) :
    u t ≤ lam ^ t * (1 + c * t / 2) ^ 2 := by
  have hlam0 : 0 ≤ lam := by linarith
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have ha : 0 < 1 + c * t / 2 := by positivity
    have hwt : w t ≤ lam ^ t * (1 + c * t / 2) := le_of_two_mul_le (one_le_pow₀ hlam) ha (hw t) ih
    have hp : lam ^ t ≤ lam ^ (t + 1) := pow_le_pow_right₀ hlam (Nat.le_succ t)
    have h2 : lam ^ t * (c * (1 + c * t / 2)) ≤ lam ^ (t + 1) * (c * (1 + c * t / 2) + c ^ 2 / 4) :=
      mul_le_mul hp (by linarith [sq_nonneg c]) (by positivity) (by positivity)
    calc u (t + 1) ≤ lam * u t + c * w t := hs t
      _ ≤ lam * (lam ^ t * (1 + c * t / 2) ^ 2) + c * (lam ^ t * (1 + c * t / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hlam0) (mul_le_mul_of_nonneg_left hwt hc)
      _ = lam ^ (t + 1) * (1 + c * t / 2) ^ 2 + lam ^ t * (c * (1 + c * t / 2)) := by ring
      _ ≤ lam ^ (t + 1) * (1 + c * t / 2) ^ 2
          + lam ^ (t + 1) * (c * (1 + c * t / 2) + c ^ 2 / 4) := add_le_add le_rfl h2
      _ = lam ^ (t + 1) * (1 + c * ((t + 1 : ℕ) : ℝ) / 2) ^ 2 := by push_cast; ring

/-- `2 s E m̃₂(X_t) ≤ E m̃₃(X_t) + s²`, from `m̃₂² ≤ m̃₃` and `2 s m̃₂ ≤ m̃₂² + s²` -/
theorem two_mul_int_m2n_le (hd : 0 < d) {B : Mat} (hB : IsUnit B.det) (k : ℕ) (s : ℝ) :
    2 * s * ∫ V, m2n (Walk.X B k V) ∂Walk.P k ≤ ∫ V, m3n (Walk.X B k V) ∂Walk.P k + s ^ 2 := by
  have i2 : Integrable (fun V => m2n (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path ((WinReg_m2n (d := d)).continuous_X hB k)
  have i3 : Integrable (fun V => m3n (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path ((WinReg_m3n (d := d)).continuous_X hB k)
  have i2s : Integrable (fun V => 2 * s * m2n (Walk.X B k V)) (Walk.P k) := i2.const_mul _
  have i3s : Integrable (fun V => m3n (Walk.X B k V) + s ^ 2) (Walk.P k) := i3.add (integrable_const _)
  have hpt : ∀ V, 2 * s * m2n (Walk.X B k V) ≤ m3n (Walk.X B k V) + s ^ 2 := fun V => by
    nlinarith only [m2n_sq_le_m3n hd (Walk.X_posDef B hB k V), sq_nonneg (m2n (Walk.X B k V) - s)]
  have h := integral_mono i2s i3s hpt
  rw [integral_const_mul, integral_add i3 (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact h

theorem m3n_one (hd : 0 < d) : m3n (1 : Mat) = 1 := by
  unfold m3n
  rw [Matrix.mul_one, Matrix.mul_one, trace_one, Fintype.card_fin]
  simp only [Complex.natCast_re]
  field_simp

/-- **Theorem mom (b), product form**: `E m̃₃(X_t) ≤ λ₃^t (1 + c_q τ/2)²`,
`λ₃ = 1 + b₁(ε,d) κ/d`, `τ = κ t` -/
theorem Em3n_le_prod (B : Mat) (hd : 2 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε1 : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) :
    ∫ V, m3n (Walk.X B t V) ∂Walk.P t
      ≤ (1 + b1fn (Rqc.PowerSums.ε (Setting.stepC B)) d * Rqc.PowerSums.κ d (Setting.stepC B) / d) ^ t
        * (1 + cq (Rqc.PowerSums.ε (Setting.stepC B)) * Rqc.PowerSums.κ d (Setting.stepC B) * t / 2) ^ 2 := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨C, hBB, hC, hC0, hlo, hhi, hκ⟩ := setupC B htr hε1
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  have hκ0 : 0 ≤ κ := Rqc.PowerSums.κ_nonneg hd _
  have hlam : 1 ≤ 1 + b1fn ε d * κ / d := by
    have : 0 ≤ b1fn ε d * κ / d := div_nonneg (mul_nonneg (b1_nonneg hε0 hε1 hdR) hκ0) hdR.le
    linarith
  exact iter_sq (u := fun t => ∫ V, m3n (Walk.X B t V) ∂Walk.P t)
    (w := fun t => ∫ V, m2n (Walk.X B t V) ∂Walk.P t) (c := cq ε * κ)
    hlam (mul_nonneg (cq_nonneg hε1 hε0) hκ0)
    (by show ∫ V, m3n (Walk.X B 0 V) ∂Walk.P 0 ≤ 1
        rw [int_X_zero, m3n_one hd0])
    (two_mul_int_m2n_le hd0 hB)
    (fun k => int_step_le WinReg_m3n hB WinReg_m2n (cq ε * κ)
      (fun Y hY => by
        have := P1_m3n_le hd hBB hC hC0 hε0 hε1 hlo hhi hY
        rw [hκ] at this
        exact this.trans (le_of_eq (by ring))) k) t

/-- **Theorem mom (b)**: `E m̃₃(X_t) ≤ e^{6.65 τ/d} (1 + 1.6285 τ)²`, `τ = κ t` -/
theorem Em3n_le (B : Mat) (hd : 16 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ V, m3n (Walk.X B t V) ∂Walk.P t
      ≤ Real.exp (6.65 * (Rqc.PowerSums.κ d (Setting.stepC B) * t) / d)
        * (1 + 1.6285 * (Rqc.PowerSums.κ d (Setting.stepC B) * t)) ^ 2 := by
  have h := Em3n_le_prod B (by omega) htr (by linarith) t
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hε1 : ε < 1 := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdR16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ0 : 0 ≤ κ := Rqc.PowerSums.κ_nonneg (by omega) _
  have hp := pow_le_exp (b1_nonneg hε0 hε1 hdR) (b1_le ε d hε0 hε hdR16) hκ0 hdR t
  have hcq := cq_nonneg hε1 hε0
  have hτ : 0 ≤ κ * t := mul_nonneg hκ0 (Nat.cast_nonneg t)
  have hc : 1 + cq ε * κ * t / 2 ≤ 1 + 1.6285 * (κ * t) := by
    linarith [mul_le_mul_of_nonneg_right (cq_le ε hε) hτ]
  have hc0 : 0 ≤ 1 + cq ε * κ * t / 2 := by positivity
  exact h.trans (mul_le_mul hp (pow_le_pow_left₀ hc0 hc 2) (sq_nonneg _) (Real.exp_pos _).le)

/-- **Theorem mom (a)**: `E m̃₂(X_t) ≤ e^{6.65 τ/d} (1 + 1.6285 τ)`, `τ = κ t` -/
theorem Em2n_le (B : Mat) (hd : 16 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ V, m2n (Walk.X B t V) ∂Walk.P t
      ≤ Real.exp (6.65 * (Rqc.PowerSums.κ d (Setting.stepC B) * t) / d)
        * (1 + 1.6285 * (Rqc.PowerSums.κ d (Setting.stepC B) * t)) := by
  have hε1 : Rqc.PowerSums.ε (Setting.stepC B) < 1 := by linarith
  obtain ⟨C, hBB, -, -, hlo, -, -⟩ := setupC B htr hε1
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := Rqc.PowerSums.κ_nonneg (by omega) _
  exact le_of_two_mul_le (Real.one_le_exp (by positivity)) (by positivity)
    (two_mul_int_m2n_le (by omega) hB t) (Em3n_le B hd htr hε t)

end walk

end LogFree
