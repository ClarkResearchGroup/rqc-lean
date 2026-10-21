import ExactEntropy.Od.Normalised
import ExactEntropy.Od.Scalar
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.Basic
import RqcLean.Matrix.SqrtResolvent
import RqcLean.Matrix.UnitaryInvariant
import RqcLean.Spectral.PowerSums

/-!
# Od/StepM2: one step and iteration for `m̃₂` (od plan, row `StepM2`; `od_note.tex` Lemma M2, Thm mom (a))

Throughout, `C` is Hermitian and traceless with `−ε ⪯ C ⪯ ε`, `C′ = cp C u = u C uᴴ`,
`k = re tr C² /(d²−1)` and `κ = d k` (so `κ = Rqc.PowerSums.κ` for `C = B Bᴴ − 1`).

* degree-2 twirl glue (real forms, general Hermitian `P, Q`):
  `int_t2_zero`, `int_t2_sq_gen`, `int_t2_mul` (`∫ tr(PC′) tr(QC′) = k(tr PQ − tr P tr Q/d)`),
  `int_t1_gen`, `int_t1_mul` (`∫ tr(PC′QC′) = k(tr P tr Q − tr PQ/d)`);
* pathwise: `abs_re_trace_le` (`|tr(PX)| ≤ ε tr P` for `P ⪰ 0`, `±X ⪯ ε`), `m2n_path_le`;
* **`P1_m2n_le`**: `P1 B m2n Y ≤ m2n Y (1 + β₂κ/d) + κ/(1−ε)²`, `β₂ = 4ε/(1−ε)`;
* **`Em2n_le`**: `E m̃₂(X_t) ≤ e^{0.125 τ/d} (1 + τ/(1−ε)²)`, `τ = κ t`.
-/

open Rqc.SqrtResolvent
open Matrix MeasureTheory Rqc
open scoped ComplexOrder

noncomputable section

namespace Od

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

open Route2

/-! ## Degree-two twirl glue -/

section twirl

theorem trace_coe_re_of_herm {P : Mat} (hP : P.IsHermitian) : ((P.trace.re : ℝ) : ℂ) = P.trace := by
  have h := Rqc.trace_mul_herm_real P 1 hP isHermitian_one
  rwa [Matrix.mul_one] at h

theorem trace_mul_coe_re {P Q : Mat} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (((P * Q).trace.re : ℝ) : ℂ) = (P * Q).trace :=
  Rqc.trace_mul_herm_real P Q hP hQ

theorem int_sub3 {f g h : UG d → ℝ} (hf : Integrable f haarU) (hg : Integrable g haarU)
    (hh : Integrable h haarU) :
    ∫ U, (f U - g U - h U) ∂haarU = ∫ U, f U ∂haarU - ∫ U, g U ∂haarU - ∫ U, h U ∂haarU := by
  have e := integral_sub (hf.sub hg) hh
  simp only [Pi.sub_apply] at e
  rw [e, integral_sub hf hg]

theorem int_t2_zero (A C : Mat) (hd : 0 < d) (hC0 : C.trace = 0) :
    ∫ U, t2 A C U ∂haarU = 0 := by
  have hc : Continuous fun U : UG d => (A * cp C U).trace :=
    (continuous_const.matrix_mul (continuous_cp C)).matrix_trace
  unfold t2
  rw [integral_re_haarU hc, int_cp_lin A C hd, hC0]; simp

theorem t2_add (P Q C : Mat) (U : UG d) : t2 (P + Q) C U = t2 P C U + t2 Q C U := by
  unfold t2; rw [Matrix.add_mul, trace_add, Complex.add_re]

/-- `∫ tr(P C′)² = k (tr P² − (tr P)²/d)` for Hermitian `P` -/
theorem int_t2_sq_gen (P C : Mat) (hd : 2 ≤ d) (hP : P.IsHermitian) (hC : C.IsHermitian)
    (hC0 : C.trace = 0) :
    ∫ U, t2 P C U ^ 2 ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * ((P * P).trace.re - P.trace.re ^ 2 / d) := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set r := P.trace.re with hr
  have hPr : P.trace = (r : ℂ) := (trace_coe_re_of_herm hP).symm
  have hPP : (P * P).trace = (((P * P).trace.re : ℝ) : ℂ) := (trace_mul_coe_re hP hP).symm
  set Φ : Mat := P - (((r / d : ℝ) : ℝ) : ℂ) • (1 : Mat) with hΦ
  have hpt : ∀ U : UG d, t2 Φ C U = t2 P C U := by
    intro U
    simp only [t2, hΦ, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, trace_cp, hC0]
    simp
  have hΦ0 : Φ.trace = 0 := by
    rw [hΦ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hPr,
      smul_eq_mul]
    push_cast
    field_simp
    ring
  have hΦΦ : (Φ * Φ).trace = (((P * P).trace.re - r ^ 2 / d : ℝ) : ℂ) := by
    rw [hΦ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hPr]
    rw [hPP]
    push_cast
    simp only [smul_eq_mul, Fintype.card_fin, Complex.ofReal_re]
    field_simp
    ring
  have hp : (C * C).trace = (((C * C).trace.re : ℝ) : ℂ) := trace_herm_sq C hC.eq
  have h := int_t2_sq Φ C hd (herm_shift P hP _) hC hΦ0 hC0 _ _ hΦΦ hp
  simp_rw [hpt] at h
  rw [h]; ring

/-- polarised twirl: `∫ tr(P C′) tr(Q C′) = k (tr PQ − tr P tr Q/d)` -/
theorem int_t2_mul (P Q C : Mat) (hd : 2 ≤ d) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hC : C.IsHermitian) (hC0 : C.trace = 0) :
    ∫ U, t2 P C U * t2 Q C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * ((P * Q).trace.re - P.trace.re * Q.trace.re / d) := by
  have hPQ := int_t2_sq_gen (P + Q) C hd (hP.add hQ) hC hC0
  have hPP := int_t2_sq_gen P C hd hP hC hC0
  have hQQ := int_t2_sq_gen Q C hd hQ hC hC0
  have hpt : ∀ U, t2 P C U * t2 Q C U
      = (t2 (P + Q) C U ^ 2 - t2 P C U ^ 2 - t2 Q C U ^ 2) / 2 := fun U => by
    rw [t2_add]; ring
  simp_rw [hpt]
  have i1 : Integrable (fun U => t2 (P + Q) C U ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_t2 (P + Q) C).pow 2)
  have i2 : Integrable (fun U => t2 P C U ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_t2 P C).pow 2)
  have i3 : Integrable (fun U => t2 Q C U ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_t2 Q C).pow 2)
  rw [integral_div, int_sub3 i1 i2 i3, hPQ, hPP, hQQ]
  have e1 : ((P + Q) * (P + Q)).trace.re
      = (P * P).trace.re + 2 * (P * Q).trace.re + (Q * Q).trace.re := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      Matrix.trace_mul_comm Q P]
    simp only [Complex.add_re]; ring
  have e2 : (P + Q).trace.re = P.trace.re + Q.trace.re := by rw [trace_add, Complex.add_re]
  rw [e1, e2]; ring

/-- `∫ tr(A C′ A C′) = k ((tr A)² − tr A²/d)` for Hermitian `A`, traceless `C` -/
theorem int_t1_gen (A C : Mat) (hd : 2 ≤ d) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (hC0 : C.trace = 0) :
    ∫ U, t1 A C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (A.trace.re ^ 2 - (A * A).trace.re / d) := by
  have hc : Continuous fun U : UG d => (A * cp C U * A * cp C U).trace :=
    (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
      continuous_const).matrix_mul (continuous_cp C)).matrix_trace
  unfold t1
  rw [integral_re_haarU hc, int_cp_AVAV A C hd, hC0, ← trace_coe_re_of_herm hA, ← trace_mul_coe_re hA hA,
    trace_herm_sq C hC.eq]
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2 : ((d : ℝ) ^ 2 - 1) ≠ 0 := sq_sub_one_ne_zero_real hd
  set x := A.trace.re
  set y := (A * A).trace.re
  set p := (C * C).trace.re
  have : ((d : ℂ) * (x : ℂ) ^ 2 - (y : ℂ)) / (d * (d ^ 2 - 1)) * (p : ℂ)
      + ((d : ℂ) * (y : ℂ) - (x : ℂ) ^ 2) / (d * (d ^ 2 - 1)) * 0 ^ 2
      = ((p / ((d : ℝ) ^ 2 - 1) * (x ^ 2 - y / d) : ℝ) : ℂ) := by
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hdr
    have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hd2
    push_cast
    field_simp
    ring
  rw [this]
  simp only [Complex.ofReal_re]

/-- `tr(P C′ Q C′)` (real part) -/
def t1m (P Q C : Mat) (U : UG d) : ℝ := (P * cp C U * Q * cp C U).trace.re

theorem continuous_t1m (P Q C : Mat) : Continuous (t1m (d := d) P Q C) :=
  Rqc.continuous_re_trace_of_continuous _ (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
    continuous_const).matrix_mul (continuous_cp C))

/-- polarised twirl: `∫ tr(P C′ Q C′) = k (tr P tr Q − tr PQ/d)` -/
theorem int_t1_mul (P Q C : Mat) (hd : 2 ≤ d) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hC : C.IsHermitian) (hC0 : C.trace = 0) :
    ∫ U, t1m P Q C U ∂haarU
      = (C * C).trace.re / ((d : ℝ) ^ 2 - 1) * (P.trace.re * Q.trace.re - (P * Q).trace.re / d) := by
  have hPQ := int_t1_gen (P + Q) C hd (hP.add hQ) hC hC0
  have hPP := int_t1_gen P C hd hP hC hC0
  have hQQ := int_t1_gen Q C hd hQ hC hC0
  have hpt : ∀ U, t1m P Q C U = (t1 (P + Q) C U - t1 P C U - t1 Q C U) / 2 := fun U => by
    unfold t1m t1
    have e : (Q * cp C U * P * cp C U).trace = (P * cp C U * Q * cp C U).trace := by
      rw [Matrix.mul_assoc (Q * cp C U), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have e2 : (P + Q) * cp C U * (P + Q) * cp C U = P * cp C U * P * cp C U
        + P * cp C U * Q * cp C U + Q * cp C U * P * cp C U + Q * cp C U * Q * cp C U := by
      noncomm_ring
    rw [e2, trace_add, trace_add, trace_add, e]
    simp only [Complex.add_re]; ring
  simp_rw [hpt]
  have i1 : Integrable (fun U => t1 (P + Q) C U) haarU :=
    integrable_haarU_of_continuous _ (continuous_t1 (P + Q) C)
  have i2 : Integrable (fun U => t1 P C U) haarU :=
    integrable_haarU_of_continuous _ (continuous_t1 P C)
  have i3 : Integrable (fun U => t1 Q C U) haarU :=
    integrable_haarU_of_continuous _ (continuous_t1 Q C)
  rw [integral_div, int_sub3 i1 i2 i3, hPQ, hPP, hQQ]
  have e1 : ((P + Q) * (P + Q)).trace.re
      = (P * P).trace.re + 2 * (P * Q).trace.re + (Q * Q).trace.re := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      Matrix.trace_mul_comm Q P]
    simp only [Complex.add_re]; ring
  have e2 : (P + Q).trace.re = P.trace.re + Q.trace.re := by rw [trace_add, Complex.add_re]
  rw [e1, e2]; ring

end twirl

/-! ## Pathwise facts -/

section pathwise

/-- `|re tr(P X)| ≤ c re tr P` for `P ⪰ 0`, `−c ⪯ X ⪯ c` -/
theorem abs_re_trace_le {P X : Mat} (hP : P.PosSemidef) {c : ℝ}
    (hlo : (X + c • (1 : Mat)).PosSemidef) (hhi : (c • (1 : Mat) - X).PosSemidef) :
    |(P * X).trace.re| ≤ c * P.trace.re := by
  have h1 := Rqc.re_trace_mul_nonneg hP hhi
  have h2 := Rqc.re_trace_mul_nonneg hP hlo
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_add,
    trace_smul, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem re_trace_lin (G X : Mat) (a : ℝ) :
    (G * (X - a • (1 : Mat))).trace.re = (G * X).trace.re - a * G.trace.re := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, Complex.sub_re, re_trace_smul]

theorem re_trace_quad (Γ X : Mat) (a : ℝ) :
    (Γ * (X - a • (1 : Mat)) * Γ * (X - a • (1 : Mat))).trace.re
      = (Γ * X * Γ * X).trace.re - 2 * a * (Γ * Γ * X).trace.re + a ^ 2 * (Γ * Γ).trace.re := by
  have e : Γ * (X - a • (1 : Mat)) * Γ * (X - a • (1 : Mat))
      = Γ * X * Γ * X - a • (Γ * X * Γ) - a • (Γ * Γ * X) + (a ^ 2) • (Γ * Γ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    module
  have e2 : (Γ * X * Γ).trace = (Γ * Γ * X).trace := by
    rw [Matrix.trace_mul_comm (Γ * X) Γ, Matrix.mul_assoc]
  rw [e, trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re]
  simp only [trace_smul, Complex.real_smul, Complex.re_ofReal_mul, e2]
  ring

/-- the scalar core of Lemma M2 (pathwise): with `s = (1+a)⁻¹ = 1 − a + a² s` -/
theorem m2_scalar {q a l Q ε : ℝ} (ha : |a| ≤ ε) (hε1 : ε < 1)
    (hl : |l| ≤ 2 * ε * q) (hQ : 0 ≤ Q) :
    q + 2 * (1 + a)⁻¹ * l + ((1 + a)⁻¹) ^ 2 * Q
      ≤ q + 2 * l - 2 * a * l + 4 * ε * q * a ^ 2 / (1 - ε) + Q / (1 - ε) ^ 2 := by
  have ha' := abs_le.mp ha
  have h1e : 0 < 1 - ε := by linarith
  have h1a : 0 < 1 + a := by linarith
  set s := (1 + a)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.mpr h1a
  have hs1 : s ≤ 1 / (1 - ε) := by
    rw [hs, ← one_div]; exact one_div_le_one_div_of_le h1e (by linarith)
  have hsa : s = 1 - a + a ^ 2 * s := by
    rw [hs]; field_simp; ring
  have hsq : s ^ 2 ≤ 1 / (1 - ε) ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]; exact pow_le_pow_left₀ hs0.le hs1 2
  have hQ2 : s ^ 2 * Q ≤ Q / (1 - ε) ^ 2 := by
    rw [div_eq_mul_one_div, mul_comm Q]; exact mul_le_mul_of_nonneg_right hsq hQ
  have hl' : s * l ≤ 2 * ε * q / (1 - ε) := by
    calc s * l ≤ s * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) hs0.le
      _ ≤ (1 / (1 - ε)) * (2 * ε * q) := mul_le_mul hs1 hl (abs_nonneg l) (by positivity)
      _ = 2 * ε * q / (1 - ε) := by ring
  have hlin : 2 * s * l = 2 * l - 2 * a * l + 2 * a ^ 2 * (s * l) := by
    conv_lhs => rw [hsa]
    ring
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have : 2 * a ^ 2 * (s * l) ≤ 2 * a ^ 2 * (2 * ε * q / (1 - ε)) :=
    mul_le_mul_of_nonneg_left hl' (by positivity)
  have e : 2 * a ^ 2 * (2 * ε * q / (1 - ε)) = 4 * ε * q * a ^ 2 / (1 - ε) := by ring
  linarith

variable {F : Matrix (Fin d) (Fin d) ℂ}

theorem Gam_isHermitian (F : Mat) : (Gam F).IsHermitian := Gam_herm F

theorem Gam_sq_psd (F : Mat) : (Gam F * Gam F).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Gam F)
  rwa [(Gam_herm F)] at h

theorem re_trace_Gam (hT : 0 < Tr F) : (Gam F).trace.re = 1 := by
  have h := congrArg Complex.re (trace_Gam hT)
  simpa using h

/-- pathwise bound of Lemma M2 in the frame -/
theorem m2n_path_le (hT : 0 < Tr F) {C' : Mat} (hC' : C'.IsHermitian) {ε : ℝ}
    (hε1 : ε < 1) (hlo : (C' + ε • (1 : Mat)).PosSemidef) (hhi : (ε • (1 : Mat) - C').PosSemidef) :
    m2n (Fᴴ * (1 + C') * F)
      ≤ (d : ℝ) * ((Gam F * Gam F).trace.re + 2 * (Gam F * Gam F * C').trace.re
          - 2 * (Gam F * C').trace.re * (Gam F * Gam F).trace.re
          - 2 * ((Gam F * C').trace.re * (Gam F * Gam F * C').trace.re)
          + 2 * (Gam F * C').trace.re ^ 2 * (Gam F * Gam F).trace.re
          + 4 * ε * (Gam F * Gam F).trace.re * (Gam F * C').trace.re ^ 2 / (1 - ε)
          + ((Gam F * C' * Gam F * C').trace.re
              - 2 * ((Gam F * C').trace.re * (Gam F * Gam F * C').trace.re)
              + (Gam F * C').trace.re ^ 2 * (Gam F * Gam F).trace.re) / (1 - ε) ^ 2) := by
  have ha : |(Gam F * C').trace.re| ≤ ε := abs_a_le hT hlo hhi
  have h1a : 1 + (Gam F * C').trace.re ≠ 0 := by
    have := (abs_le.mp ha).1; intro h; linarith
  rw [m2n_step_centred hT C' h1a]
  set a := (Gam F * C').trace.re with hadef
  set q := (Gam F * Gam F).trace.re with hq
  have hq0 : 0 ≤ q := by
    have := (Gam_sq_psd F).trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  have hL : |(Gam F * Gam F * C').trace.re| ≤ ε * q := abs_re_trace_le (Gam_sq_psd F) hlo hhi
  have hl : |(Gam F * Gam F * (C' - a • (1 : Mat))).trace.re| ≤ 2 * ε * q := by
    rw [re_trace_lin]
    have := abs_sub (Gam F * Gam F * C').trace.re (a * q)
    rw [abs_mul, abs_of_nonneg hq0] at this
    have := mul_le_mul_of_nonneg_right ha hq0
    linarith
  have hMc : (C' - a • (1 : Mat)).IsHermitian := by
    have := herm_shift C' hC' a
    simpa [Complex.coe_smul] using this
  have hQ : 0 ≤ (Gam F * (C' - a • (1 : Mat)) * Gam F * (C' - a • (1 : Mat))).trace.re :=
    re_trace_GMGM_nonneg (Mfr F) hMc
  have hsc := m2_scalar ha hε1 hl hQ
  rw [re_trace_lin, re_trace_quad] at hsc ⊢
  rw [← hq] at hsc ⊢
  exact mul_le_mul_of_nonneg_left (by linear_combination hsc) (Nat.cast_nonneg d)

end pathwise

/-! ## Integration of the pathwise bound -/

section integrate

theorem integrable_comb5 {f1 f2 f3 f4 f5 : UG d → ℝ} (h1 : Integrable f1 haarU)
    (h2 : Integrable f2 haarU) (h3 : Integrable f3 haarU) (h4 : Integrable f4 haarU)
    (h5 : Integrable f5 haarU) (c0 c1 c2 c3 c4 c5 : ℝ) :
    Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U + c4 * f4 U + c5 * f5 U) haarU :=
  (((((integrable_const c0).add (h1.const_mul c1)).add (h2.const_mul c2)).add
    (h3.const_mul c3)).add (h4.const_mul c4)).add (h5.const_mul c5)

theorem int_comb5 {f1 f2 f3 f4 f5 : UG d → ℝ} (h1 : Integrable f1 haarU)
    (h2 : Integrable f2 haarU) (h3 : Integrable f3 haarU) (h4 : Integrable f4 haarU)
    (h5 : Integrable f5 haarU) (c0 c1 c2 c3 c4 c5 : ℝ) :
    ∫ U, (c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U + c4 * f4 U + c5 * f5 U) ∂haarU
      = c0 + c1 * ∫ U, f1 U ∂haarU + c2 * ∫ U, f2 U ∂haarU + c3 * ∫ U, f3 U ∂haarU
        + c4 * ∫ U, f4 U ∂haarU + c5 * ∫ U, f5 U ∂haarU := by
  have s1 : Integrable (fun U => c0 + c1 * f1 U) haarU := (integrable_const c0).add (h1.const_mul c1)
  have s2 : Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U) haarU := s1.add (h2.const_mul c2)
  have s3 : Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U) haarU :=
    s2.add (h3.const_mul c3)
  have s4 : Integrable (fun U => c0 + c1 * f1 U + c2 * f2 U + c3 * f3 U + c4 * f4 U) haarU :=
    s3.add (h4.const_mul c4)
  rw [integral_add s4 (h5.const_mul c5), integral_add s3 (h4.const_mul c4),
    integral_add s2 (h3.const_mul c3), integral_add s1 (h2.const_mul c2),
    integral_add (integrable_const c0) (h1.const_mul c1), integral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

/-- the final real inequality of Lemma M2 -/
theorem m2_final {d q c3 k v w : ℝ} (hd : 0 < d) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqc : q ^ 2 ≤ c3)
    (hk : 0 ≤ k) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    d * q + 2 * d * 0 + (-2 * d * q) * 0 + (-2 * d - 2 * d * w) * (k * (c3 - 1 * q / d))
      + (2 * d * q + d * q * v + d * q * w) * (k * (q - 1 / d)) + (d * w) * (k * (1 - q / d))
      ≤ d * q * (1 + v * k) + d * k * w := by
  have e : d * q + 2 * d * 0 + (-2 * d * q) * 0 + (-2 * d - 2 * d * w) * (k * (c3 - 1 * q / d))
      + (2 * d * q + d * q * v + d * q * w) * (k * (q - 1 / d)) + (d * w) * (k * (1 - q / d))
      - (d * q * (1 + v * k) + d * k * w)
      = 2 * (d * k) * (q ^ 2 - c3) + (d * q * v * k) * (q - 1 - 1 / d)
        + (d * k * w) * (q ^ 2 - 2 * c3) := by
    field_simp; ring
  have hc3 : 0 ≤ c3 := le_trans (sq_nonneg q) hqc
  have t1 : 2 * (d * k) * (q ^ 2 - c3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hdi : 0 < 1 / d := by positivity
  have t2 : (d * q * v * k) * (q - 1 - 1 / d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have t3 : (d * k * w) * (q ^ 2 - 2 * c3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

end integrate

/-! ## Lemma M2 (one step) -/

section onestep

variable {B C : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}

theorem cp_lo (hlo : (ε • (1 : Mat) + C).PosSemidef) (u : UG d) :
    (cp C u + ε • (1 : Mat)).PosSemidef := by
  rw [← conj_add_smul]
  have h := hlo.mul_mul_conjTranspose_same (u : Mat)
  exact h

theorem cp_hi (hhi : (ε • (1 : Mat) - C).PosSemidef) (u : UG d) :
    (ε • (1 : Mat) - cp C u).PosSemidef := by
  rw [← conj_sub_smul]
  exact hhi.mul_mul_conjTranspose_same (u : Mat)

theorem integrable_frame {f : Mat → ℝ} (hf : Variance.WinReg f) (hfs : Rqc.IsSpectral f)
    (hBB : B * Bᴴ = 1 + C) (hB : IsUnit B.det) {F : Mat} (hY : (F * Fᴴ).PosDef) :
    Integrable (fun u => f (Fᴴ * (1 + cp C u) * F)) haarU := by
  have h := Variance.integrable_comp_step hf hB hY
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  exact spectral_step_frame hfs hBB F u

/-- frame facts: `q = tr Γ² ∈ [0,1]`, `q² ≤ tr Γ³` -/
theorem frame_facts (hd : 0 < d) {F : Mat} (hF : IsUnit F.det) (hY : (F * Fᴴ).PosDef) :
    0 ≤ (Gam F * Gam F).trace.re ∧ (Gam F * Gam F).trace.re ≤ 1
      ∧ (Gam F * Gam F).trace.re ^ 2 ≤ (Gam F * Gam F * Gam F).trace.re := by
  have hT : 0 < Tr F := Tr_pos hd hF
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ (Gam F * Gam F).trace.re := (Complex.nonneg_iff.mp (Gam_sq_psd F).trace_nonneg).1
  have h1 := m2n_le hd hY
  rw [m2n_swap, m2n_frame hT] at h1
  have h2 := m2n_sq_le_m3n hd hY
  rw [m2n_swap, m2n_frame hT, m3n_swap, m3n_frame hT] at h2
  refine ⟨h0, ?_, ?_⟩
  · exact le_of_mul_le_mul_left (by linarith : (d : ℝ) * _ ≤ d * 1) hdR
  · rw [mul_pow] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)

/-- **Lemma M2**: `P m̃₂ (Y) ≤ m̃₂(Y)(1 + β₂ κ/d) + κ/(1−ε)²`, `β₂ = 4ε/(1−ε)`,
`κ = d tr C²/(d²−1)` -/
theorem P1_m2n_le (hd : 2 ≤ d) (hBB : B * Bᴴ = 1 + C) (hC : C.IsHermitian) (hC0 : C.trace = 0)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hlo : (ε • (1 : Mat) + C).PosSemidef)
    (hhi : (ε • (1 : Mat) - C).PosSemidef) {Y : Mat} (hY : Y.PosDef) :
    Variance.P1 B m2n Y
      ≤ m2n Y * (1 + 4 * ε / (1 - ε) * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d)
        + (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) / (1 - ε) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  obtain ⟨F, hF, rfl⟩ := exists_frame hY
  have hT : 0 < Tr F := Tr_pos hd0 hF
  obtain ⟨hq0, hq1, hqc⟩ := frame_facts hd0 hF hY
  have hint := integrable_frame WinReg_m2n m2n_spectral hBB hB (C := C) hY
  rw [P1_frame m2n_spectral hBB F, m2n_swap F, m2n_frame hT]
  have hΓ := Gam_isHermitian F
  have hΓ2 : (Gam F * Gam F).IsHermitian := (Gam_sq_psd F).1
  have htr := re_trace_Gam hT
  set Γ := Gam F with hΓdef
  set q := (Γ * Γ).trace.re with hqdef
  set c3 := (Γ * Γ * Γ).trace.re with hc3def
  set k := (C * C).trace.re / ((d : ℝ) ^ 2 - 1) with hkdef
  have hk : 0 ≤ k := by
    have h := Rqc.trace_conjTranspose_mul_self_eq C
    rw [hC.eq] at h
    have hd1 : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [hkdef, h, Complex.ofReal_re]; exact div_nonneg (Rqc.frobSq_nonneg _) hd1
  have h1e : 0 < 1 - ε := by linarith
  set v := 4 * ε / (1 - ε) with hv
  set w := 1 / (1 - ε) ^ 2 with hw
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  -- the pathwise bound, rewritten as a combination of five twirl integrands
  have hpt : ∀ u, m2n (Fᴴ * (1 + cp C u) * F)
      ≤ (d * q) + (2 * d) * t2 (Γ * Γ) C u + (-2 * d * q) * t2 Γ C u
        + (-2 * d - 2 * d * w) * (t2 Γ C u * t2 (Γ * Γ) C u)
        + (2 * d * q + d * q * v + d * q * w) * (t2 Γ C u ^ 2) + (d * w) * t1 Γ C u := by
    intro u
    refine (m2n_path_le hT (cp_herm hC u) hε1 (cp_lo hlo u) (cp_hi hhi u)).trans (le_of_eq ?_)
    unfold t1 t2
    rw [hv, hw]
    field_simp
    ring
  have i1 : Integrable (fun u => t2 (Γ * Γ) C u) haarU :=
    integrable_haarU_of_continuous _ (continuous_t2 _ _)
  have i2 : Integrable (fun u => t2 Γ C u) haarU := integrable_haarU_of_continuous _ (continuous_t2 _ _)
  have i3 : Integrable (fun u => t2 Γ C u * t2 (Γ * Γ) C u) haarU :=
    integrable_haarU_of_continuous _ ((continuous_t2 _ _).mul (continuous_t2 _ _))
  have i4 : Integrable (fun u => t2 Γ C u ^ 2) haarU :=
    integrable_haarU_of_continuous _ ((continuous_t2 _ _).pow 2)
  have i5 : Integrable (fun u => t1 Γ C u) haarU := integrable_haarU_of_continuous _ (continuous_t1 _ _)
  have hmono := integral_mono hint (integrable_comb5 i1 i2 i3 i4 i5 _ _ _ _ _ _) hpt
  rw [int_comb5 i1 i2 i3 i4 i5] at hmono
  rw [int_t2_zero _ _ hd0 hC0, int_t2_zero _ _ hd0 hC0, int_t2_mul _ _ _ hd hΓ hΓ2 hC hC0,
    int_t2_sq_gen _ _ hd hΓ hC hC0, int_t1_gen _ _ hd hΓ hC hC0, htr] at hmono
  rw [← hkdef, ← Matrix.mul_assoc, ← hc3def] at hmono
  have hfin := m2_final hdR hq0 hq1 hqc hk hv0 hw0
  have e1 : (d : ℝ) * q * (1 + v * ((d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1)) / d)
      = d * q * (1 + v * k) := by rw [hkdef]; field_simp
  have e2 : (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) / (1 - ε) ^ 2 = d * k * w := by
    rw [hkdef, hw]; field_simp
  rw [e1, e2]
  have e3 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  rw [e3] at hmono
  linarith

end onestep

/-! ## The walk: setup and iteration -/

section walk

/-- the repo's standing hypotheses produce `C = B Bᴴ − 1` with the one-step hypotheses
(as in `Route2.var_S_route2`) -/
theorem setupC (B : Mat) (htr : (Bᴴ * B).trace.re = d) :
    ∃ C : Mat, B * Bᴴ = 1 + C ∧ C.IsHermitian ∧ C.trace = 0
      ∧ (Rqc.PowerSums.ε (Setting.stepC B) • (1 : Mat) + C).PosSemidef
      ∧ (Rqc.PowerSums.ε (Setting.stepC B) • (1 : Mat) - C).PosSemidef
      ∧ (d : ℝ) * (C * C).trace.re / ((d : ℝ) ^ 2 - 1) = Rqc.PowerSums.κ d (Setting.stepC B) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  have heig : ∀ i, |(isHermitian_conjTranspose_mul_self B).eigenvalues i - 1| ≤ ε := fun i => by
    have h := norm_le_pi_norm (Setting.stepC B) i
    rwa [Real.norm_eq_abs] at h
  have heig' : ∀ i, 1 - ε ≤ (isHermitian_conjTranspose_mul_self B).eigenvalues i ∧
      (isHermitian_conjTranspose_mul_self B).eigenvalues i ≤ 1 + ε := fun i => by
    have := abs_le.mp (heig i); constructor <;> linarith
  set C : Mat := B * Bᴴ - 1 with hCdef
  have hBB : B * Bᴴ = 1 + C := by rw [hCdef]; abel
  have hC : Cᴴ = C := by
    rw [hCdef, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hH' := isHermitian_mul_conjTranspose_self B
  have heigBB : ∀ i, 1 - ε ≤ hH'.eigenvalues i ∧ hH'.eigenvalues i ≤ 1 + ε := fun i => by
    rw [Variance.eig_mul_conj_eq B]; exact heig' i
  have hup : (ε • (1 : Mat) - C).PosSemidef := by
    have e : ε • (1 : Mat) - C = (1 + ε) • (1 : Mat) - B * Bᴴ := by
      rw [hCdef, add_smul, one_smul]; abel
    rw [e]; exact Variance.psd_sub_of_eig_le hH' fun i => (heigBB i).2
  have hlw : (ε • (1 : Mat) + C).PosSemidef := by
    have e : ε • (1 : Mat) + C = B * Bᴴ - (1 - ε) • (1 : Mat) := by
      rw [hCdef, sub_smul, one_smul]; abel
    rw [e]; exact Variance.psd_sub_of_eig_ge hH' fun i => (heigBB i).1
  refine ⟨C, hBB, hC, trace_C_zero B htr, hlw, hup, ?_⟩
  rw [p2_eq_trace B]; unfold Rqc.PowerSums.κ; ring

theorem kappa_nonneg (B : Mat) (hd : 2 ≤ d) : 0 ≤ Rqc.PowerSums.κ d (Setting.stepC B) := by
  unfold Rqc.PowerSums.κ
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have : 0 ≤ (d : ℝ) ^ 2 - 1 := by nlinarith
  exact div_nonneg (mul_nonneg (by positivity) (Rqc.PowerSums.p2_nonneg _)) this

/-- linear recursion `u (k+1) ≤ λ u k + c`, `u 0 ≤ 1` -/
theorem iter_lin {u : ℕ → ℝ} {lam c : ℝ} (hlam : 1 ≤ lam) (hc : 0 ≤ c) (h0 : u 0 ≤ 1)
    (hs : ∀ k, u (k + 1) ≤ lam * u k + c) (t : ℕ) : u t ≤ lam ^ t * (1 + t * c) := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hp : 1 ≤ lam ^ (t + 1) := one_le_pow₀ hlam
    calc u (t + 1) ≤ lam * u t + c := hs t
      _ ≤ lam * (lam ^ t * (1 + t * c)) + lam ^ (t + 1) * c :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith))
            (le_mul_of_one_le_left hc hp)
      _ = lam ^ (t + 1) * (1 + ((t + 1 : ℕ) : ℝ) * c) := by push_cast; ring

/-- `(1 + βκ/d)^t ≤ e^{β' τ/d}` for `β ≤ β'`, `τ = κ t` -/
theorem pow_le_exp {β β' κ d : ℝ} (hβ : 0 ≤ β) (hββ : β ≤ β') (hκ : 0 ≤ κ) (hd : 0 < d) (t : ℕ) :
    (1 + β * κ / d) ^ t ≤ Real.exp (β' * (κ * t) / d) := by
  have h0 : 0 ≤ 1 + β * κ / d := by positivity
  calc (1 + β * κ / d) ^ t ≤ Real.exp (β * κ / d) ^ t := by
        refine pow_le_pow_left₀ h0 ?_ t
        have := Real.add_one_le_exp (β * κ / d); linarith
    _ = Real.exp (t * (β * κ / d)) := (Real.exp_nat_mul _ t).symm
    _ ≤ Real.exp (β' * (κ * t) / d) := by
        apply Real.exp_le_exp.mpr
        have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have : t * (β * κ / d) = β * (κ * t) / d := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hββ (by positivity)) hd.le

theorem m2n_one (hd : 0 < d) : m2n (1 : Mat) = 1 := by
  rw [m2n_def, Matrix.mul_one, trace_one, Fintype.card_fin]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Complex.natCast_re]
  field_simp

theorem int_X_zero (f : Mat → ℝ) (B : Mat) : ∫ V, f (Walk.X B 0 V) ∂Walk.P 0 = f 1 := by
  simp [Walk.X_zero]

/-- one step of the moment recursion along the walk -/
theorem int_step_le {f : Mat → ℝ} (hf : Variance.WinReg f) {B : Mat} (hB : IsUnit B.det)
    {lam : ℝ} {g : Mat → ℝ} (hg : Variance.WinReg g) (c : ℝ)
    (hP : ∀ Y : Mat, Y.PosDef → Variance.P1 B f Y ≤ lam * f Y + c * g Y) (k : ℕ) :
    ∫ V, f (Walk.X B (k + 1) V) ∂Walk.P (k + 1)
      ≤ lam * ∫ V, f (Walk.X B k V) ∂Walk.P k + c * ∫ V, g (Walk.X B k V) ∂Walk.P k := by
  rw [Variance.integral_X_succ_W hf hB k]
  have i1 : Integrable (fun V => Variance.P1 B f (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path ((hf.P1step hB).continuous_X hB k)
  have i2 : Integrable (fun V => f (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path (hf.continuous_X hB k)
  have i3 : Integrable (fun V => g (Walk.X B k V)) (Walk.P k) :=
    Walk.integrable_of_continuous_path (hg.continuous_X hB k)
  have i23 : Integrable (fun V => lam * f (Walk.X B k V) + c * g (Walk.X B k V)) (Walk.P k) :=
    (i2.const_mul lam).add (i3.const_mul c)
  have h := integral_mono i1 i23 fun V => hP _ (Walk.X_posDef B hB k V)
  rw [integral_add (i2.const_mul lam) (i3.const_mul c), integral_const_mul,
    integral_const_mul] at h
  exact h

/-- **Theorem mom (a), product form**: `E m̃₂(X_t) ≤ (1 + β₂κ/d)^t (1 + t κ/(1−ε)²)` -/
theorem Em2n_le_prod (B : Mat) (hd : 2 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε1 : Rqc.PowerSums.ε (Setting.stepC B) < 1) (t : ℕ) :
    ∫ V, m2n (Walk.X B t V) ∂Walk.P t
      ≤ (1 + 4 * Rqc.PowerSums.ε (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B))
            * Rqc.PowerSums.κ d (Setting.stepC B) / d) ^ t
        * (1 + t * (Rqc.PowerSums.κ d (Setting.stepC B) / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2)) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨C, hBB, hC, hC0, hlo, hhi, hκ⟩ := setupC B htr
  have hB : IsUnit B.det := Variance.isUnit_det_of_BB hε1 hBB hlo
  have hκ0 : 0 ≤ κ := kappa_nonneg B hd
  have h1e : 0 < 1 - ε := by linarith
  refine iter_lin (u := fun t => ∫ V, m2n (Walk.X B t V) ∂Walk.P t) ?_ (by positivity) ?_ ?_ t
  · have : 0 ≤ 4 * ε / (1 - ε) * κ / d := by positivity
    linarith
  · show ∫ V, m2n (Walk.X B 0 V) ∂Walk.P 0 ≤ 1
    rw [int_X_zero, m2n_one hd0]
  · intro k
    have h := int_step_le WinReg_m2n hB (g := fun _ => 1) (fun a b _ => ⟨continuousOn_const,
      1, fun _ _ => by simp⟩) (κ / (1 - ε) ^ 2) (lam := 1 + 4 * ε / (1 - ε) * κ / d)
      (fun Y hY => by
        have := P1_m2n_le hd hBB hC hC0 hε0 hε1 hlo hhi hY
        rw [hκ] at this
        exact this.trans (le_of_eq (by ring))) k
    simpa using h

/-- **Theorem mom (a)**: `E m̃₂(X_t) ≤ e^{0.125 τ/d} (1 + τ/(1−ε)²)`, `τ = κ t` -/
theorem Em2n_le (B : Mat) (hd : 16 ≤ d) (htr : (Bᴴ * B).trace.re = d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (t : ℕ) :
    ∫ V, m2n (Walk.X B t V) ∂Walk.P t
      ≤ Real.exp (0.125 * (Rqc.PowerSums.κ d (Setting.stepC B) * t) / d)
        * (1 + Rqc.PowerSums.κ d (Setting.stepC B) * t / (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 2) := by
  set ε := Rqc.PowerSums.ε (Setting.stepC B) with hεdef
  set κ := Rqc.PowerSums.κ d (Setting.stepC B) with hκdef
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hκ0 : 0 ≤ κ := kappa_nonneg B (by omega)
  have h := Em2n_le_prod B (by omega) htr (by linarith) t
  rw [← hεdef, ← hκdef] at h
  refine h.trans ?_
  have hp := pow_le_exp (β := 4 * ε / (1 - ε)) (β' := 0.125) (by
    have : 0 < 1 - ε := by linarith
    positivity) (by have := beta2_le ε hε0 hε; norm_num at this ⊢; linarith) hκ0 hdR t
  have e : 1 + t * (κ / (1 - ε) ^ 2) = 1 + κ * t / (1 - ε) ^ 2 := by ring
  rw [e]
  have : 0 ≤ 1 + κ * t / (1 - ε) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hp this

end walk

end Od

#print axioms Od.int_t2_mul
#print axioms Od.int_t1_mul
#print axioms Od.m2n_path_le
#print axioms Od.P1_m2n_le
#print axioms Od.Em2n_le_prod
#print axioms Od.Em2n_le
