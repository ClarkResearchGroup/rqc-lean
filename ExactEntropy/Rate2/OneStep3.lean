import ExactEntropy.Rate2.ExactT2
import ExactEntropy.Rate2.HaarMoments3
import ExactEntropy.Rate2.Bulk
import RqcLean.Matrix.Cholesky
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments
import RqcLean.Haar.Twirl3

/-!
# Rate note 2, §5: one step — pivot forms, degree-three partition values, bulk labels (l. 449–508)

Notation (l. 451–457): `U` Haar, `C̃ = UCU†`, `u = C̃₀₀`, `w = C̃₁₁`, `c = C̃₀₁` (0-indexed), pivots
`π_m = Rate.piv c m` of `I + C̃`, `x_m = π_m − 1`; `y = Rqc.DiagMoments.yP = κ(d−1)/d²`, `ω = κ/d`, `ε' = ε²/(1−ε)`.

* pivot forms on the step matrix: `Psi2_eq_integral` (`Ψ^{(2)}_m = E[(1+u)²π_{m−1}]`),
  `Psi11_eq_integral` (`Ψ^{(11)}_m = E[(1+u)π₁π_{m−1}]`, so `Ψ_e = E[(1+u)π₁²]`),
  `zeta3_eq_integral`, `zeta21_eq_integral`, `zeta111_eq_integral`
  (templates `Rate.Psi_eq_integral`, `Master2.psi_labM2_eq`, …);
* pivot algebra: `piv_zero` (`π₀ = 1 + u`), `piv_prod_two` (`π₀π₁ = Δ₂ = (1+u)(1+w) − |c|²`),
  `piv_prod_three` (`π₀π₁π₂ = Δ₃ = 1 + Σ C̃_ii + Σ_{i<j}(C̃_iiC̃_jj − |C̃_ij|²) + det C̃_{[3]}`);
* **Lemma 5.1** (`lem:deg3`): `zeta3_val`, `zeta21_val`, `zeta111_val` and the error form `zeta_deg3_err`;
* **Lemma 5.2** (`lem:bulk`): `bulk2`, `bulk11` (exact expansion to degree 3 with an `ε'ω(m−1)`
  remainder).

The Haar/pivot-form cores of `bulk2`, `bulk11` (`bulk2_core`, `bulk11_core`: column moments
`E[C̃_jj|b_k|²] = g₃ + (k−1)l₃`, the Schur remainders `|x − a + B| ≤ εB/(1−ε)`, `|x − a| ≤ B/(1−ε)`, and
`|uw − |c|²| ≤ ε²` from the column norms) are in `Rate2/Bulk.lean`. The log forms `bulk2_theta`,
`bulk11_theta` (superseded second-order route of `Main.main_coeff`; not needed for `Main.main_eps2`,
replaced by `Rate3.theta2_sharp`/`theta11_sharp`) were left sorried and have been removed.
-/

open Rqc.DiagMoments (E_det3 E_g3 E_h3 E_k3 E_offdiag E_uw det3 g3 h3 k111 k3 l3 omg)
open MeasureTheory Matrix Rqc Real

noncomputable section

namespace Rate2

section bridges

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `diag(y_A) = diag(1 + c)` (copy of the private `Rate.os2_diag_stepEig`) -/
private theorem os3_diag_stepEig :
    (diagonal fun i => (Setting.stepEig B i : ℂ))
      = diagonal fun i => ((1 + Setting.stepC B i : ℝ) : ℂ) := by
  congr 1
  funext i
  simp [Setting.stepC]

/-- `U diag(y_A) U† = I + C̃` -/
private theorem os3_cj_stepEig (V : UG d) :
    cj V (diagonal fun i => (Setting.stepEig B i : ℂ)) = 1 + CChannel.pivCt V (Setting.stepC B) := by
  rw [os3_diag_stepEig, CChannel.pivA_cj_one_add]

/-- `π₀(I + C̃) = 1 + u` on the process -/
private theorem os3_pivots_zero {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (V : UG (k + 1)) :
    Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) 0
      = 1 + (Rqc.Cubic.Ct (Setting.stepC B) V ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
  rw [os3_cj_stepEig, show (0 : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ from rfl, Walk.pivots_zero]
  simp [Rqc.Cubic.Ct, Rqc.Cubic.Dm, CChannel.pivCt]

theorem Psi2_eq_integral (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    Psi2 B m = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 2
        * Rate.piv (Setting.stepC B) (m - 1) (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h : m - 1 < k + 1 := by omega
  unfold Psi2
  simp only [h, ↓reduceDIte]
  have hne : (⟨m - 1, h⟩ : Fin (k + 1)) ≠ 0 := by
    intro h'; have := congrArg Fin.val h'; simp at this; omega
  rw [Setting.psi_stepMat, psi_labM2_eq _ _ hne]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [os3_pivots_zero, os3_cj_stepEig]
  rfl

theorem Psi11_eq_integral (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    Psi11 B m = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * Rate.piv (Setting.stepC B) 1 (by omega) U
        * Rate.piv (Setting.stepC B) (m - 1) (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h : m - 1 < k + 2 := by omega
  unfold Psi11
  simp only [h, ↓reduceDIte]
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · obtain rfl : m = 2 := by omega
    rw [show (⟨2 - 1, h⟩ : Fin (k + 2)) = 1 from rfl, Setting.psi_stepMat, psi_labM11_one_eq]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    dsimp only
    rw [os3_pivots_zero, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, os3_cj_stepEig]
    rw [pow_two, ← mul_assoc]
    rfl
  · rw [Setting.psi_stepMat, psi_labM11_eq _ _ (by show 2 ≤ m - 1; omega)]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    simp only [Real.rpow_one]
    rw [os3_pivots_zero, os3_cj_stepEig]
    rfl

theorem zeta3_eq_integral (hd : 1 ≤ d) :
    zeta3 B = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 3
      ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  unfold zeta3
  rw [← labM2_zero_one, Setting.psi_stepMat, psi_labM2_zero_eq]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only
  rw [os3_pivots_zero, show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem zeta21_eq_integral (hd : 2 ≤ d) :
    zeta21 B = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 2
        * Rate.piv (Setting.stepC B) 1 (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  unfold zeta21
  rw [← labM2_one_one, Setting.psi_stepMat, psi_labM2_eq _ _ (by simp)]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [os3_pivots_zero, os3_cj_stepEig]
  rfl

theorem zeta111_eq_integral (hd : 3 ≤ d) :
    zeta111 B = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * Rate.piv (Setting.stepC B) 1 (by omega) U * Rate.piv (Setting.stepC B) 2 (by omega) U
      ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  unfold zeta111
  rw [← labM11_two_one, Setting.psi_stepMat, psi_labM11_eq _ _ (by show 2 ≤ 2 % (k + 3); rw [Nat.mod_eq_of_lt (by omega)])]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [os3_pivots_zero, os3_cj_stepEig]
  rfl

end bridges

/-! ## Pivot algebra (`ε < 1`) -/

section algebra

/-- the third pivot via the `2 × 2` adjugate -/
private theorem os3_schurPivot_two {k : ℕ} (M : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ) :
    Rqc.schurPivot 2 (by omega) M = (M 2 2 - Ring.inverse (M 0 0 * M 1 1 - M 0 1 * M 1 0)
      * (star (M 0 2) * (M 1 1 * M 0 2 - M 0 1 * M 1 2)
        + star (M 1 2) * (M 0 0 * M 1 2 - M 1 0 * M 0 2))).re := by
  have e0 : (Fin.castLE (by omega : 2 ≤ k + 3) (0 : Fin 2)) = 0 := by ext; simp
  have e1 : (Fin.castLE (by omega : 2 ≤ k + 3) (1 : Fin 2)) = 1 := by ext; simp
  have e2 : (⟨2, by omega⟩ : Fin (k + 3)) = 2 := Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  unfold Rqc.schurPivot
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, Rqc.colAbove, Rqc.topLeft, e0, e1, e2,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Pi.star_apply]
  congr 1
  ring

/-- the second pivot explicitly (copy of the private `Rate.os2_schurPivot_one`) -/
private theorem os3_schurPivot_one {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) :
    Rqc.schurPivot 1 (by omega) M = (M 1 1 - star (M 0 1) * (M 0 0)⁻¹ * M 0 1).re := by
  unfold Rqc.schurPivot
  have hinv : (Rqc.topLeft 1 (by omega) M)⁻¹ = (M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv']
    rfl
  rw [hinv]
  simp [dotProduct, Rqc.colAbove, Matrix.smul_mulVec, mul_assoc]

/-- `π₂(I + C̃) = 1 + w − |c|²/(1+u)` (copy of the private `Rate.os2_piv_one`) -/
private theorem os3_piv_one {k : ℕ} (c : Fin (k + 2) → ℝ) (U : UG (k + 2)) :
    Rate.piv c 1 (by omega) U = 1 + (Rqc.Cubic.Ct c U 1 1).re
      - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) := by
  unfold Rate.piv
  rw [os3_schurPivot_one]
  have h00 : (1 + CChannel.pivCt U c) 0 0 = (((1 + (Rqc.Cubic.Ct c U 0 0).re : ℝ)) : ℂ) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Complex.ofReal_add, Complex.ofReal_one,
      Rqc.Cubic.Ct_diag_real]
  have h01 : (1 + CChannel.pivCt U c) 0 1 = Rqc.Cubic.Ct c U 0 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_ne (by simp), zero_add]
  have h11 : (1 + CChannel.pivCt U c) 1 1 = 1 + Rqc.Cubic.Ct c U 1 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
  rw [h00, h01, h11]
  have hs : star (Rqc.Cubic.Ct c U 0 1) * (((1 + (Rqc.Cubic.Ct c U 0 0).re : ℝ)) : ℂ)⁻¹
      * Rqc.Cubic.Ct c U 0 1
      = ((‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) : ℝ) : ℂ) := by
    rw [mul_comm (star _) _, mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_div,
      Complex.ofReal_pow, div_eq_inv_mul]
  rw [hs, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]

variable {k : ℕ} (c : Fin (k + 3) → ℝ) (U : UG (k + 3))

theorem piv_zero : Rate.piv c 0 (by omega) U = 1 + (Rqc.Cubic.Ct c U 0 0).re := by
  simp [Rate.piv, Rqc.schurPivot, dotProduct, CChannel.pivCt, Rqc.Cubic.Ct, Rqc.Cubic.Dm]

/-- `1 + u > 0` for `ε < 1` -/
private theorem os3_one_add_u_pos {d : ℕ} (c : Fin d → ℝ) (U : UG d) (hε : Rqc.PowerSums.ε c < 1)
    (j : Fin d) : 0 < 1 + (Rqc.Cubic.Ct c U j j).re := by
  have := CChannel.pivA_diag_re_le U c (Rqc.PowerSums.abs_le_eps c) j
  have h := (abs_le.1 this).1
  change 0 < 1 + (CChannel.pivCt U c j j).re
  linarith

/-- `Δ₂ = π₀π₁ = (1+u)(1+w) − |c|²` (so `(1+u)x₁ = w + uw − |c|²`, l. 525) -/
theorem piv_prod_two (hε : Rqc.PowerSums.ε c < 1) :
    Rate.piv c 0 (by omega) U * Rate.piv c 1 (by omega) U
      = (1 + (Rqc.Cubic.Ct c U 0 0).re) * (1 + (Rqc.Cubic.Ct c U 1 1).re)
        - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 := by
  have hu := os3_one_add_u_pos c U hε 0
  rw [piv_zero, os3_piv_one]
  field_simp

/-- `Δ₃ = π₀π₁π₂ = 1 + Σ_{i<3} C̃_ii + Σ_{i<j<3}(C̃_iiC̃_jj − |C̃_ij|²) + det C̃_{[3]}` (l. 476) -/
theorem piv_prod_three (hε : Rqc.PowerSums.ε c < 1) :
    Rate.piv c 0 (by omega) U * Rate.piv c 1 (by omega) U * Rate.piv c 2 (by omega) U
      = 1 + ((Rqc.Cubic.Ct c U 0 0).re + (Rqc.Cubic.Ct c U 1 1).re + (Rqc.Cubic.Ct c U 2 2).re)
        + ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2
          + (Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 2 2).re - ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2
          + (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re - ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2)
        + det3 c U := by
  have h2 := piv_prod_two c U hε
  simp only [det3]
  set a := (Rqc.Cubic.Ct c U 0 0).re
  set b := (Rqc.Cubic.Ct c U 1 1).re
  set e := (Rqc.Cubic.Ct c U 2 2).re
  set x := Rqc.Cubic.Ct c U 0 1
  set y := Rqc.Cubic.Ct c U 0 2
  set z := Rqc.Cubic.Ct c U 1 2
  have hx : Rqc.Cubic.Ct c U 1 0 = star x := (Rqc.Cubic.Ct_star c U 0 1).symm
  have hy : Rqc.Cubic.Ct c U 2 0 = star y := (Rqc.Cubic.Ct_star c U 0 2).symm
  have hMd : ∀ i : Fin (k + 3), (1 + CChannel.pivCt U c) i i
      = ((1 + (Rqc.Cubic.Ct c U i i).re : ℝ) : ℂ) := fun i => by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Complex.ofReal_add, Complex.ofReal_one,
      Rqc.Cubic.Ct_diag_real]
  have hMo : ∀ i j : Fin (k + 3), i ≠ j → (1 + CChannel.pivCt U c) i j = Rqc.Cubic.Ct c U i j :=
    fun i j h => by rw [Matrix.add_apply, Matrix.one_apply_ne h, zero_add]
  have h01 : (0 : Fin (k + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have h02 : (0 : Fin (k + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_two] at this; omega
  have h12 : (1 : Fin (k + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_two] at this; omega
  set D := (1 + a) * (1 + b) - ‖x‖ ^ 2 with hD
  have hdet : (1 + CChannel.pivCt U c) 0 0 * (1 + CChannel.pivCt U c) 1 1
      - (1 + CChannel.pivCt U c) 0 1 * (1 + CChannel.pivCt U c) 1 0 = ((D : ℝ) : ℂ) := by
    rw [hMd, hMd, hMo _ _ h01, hMo _ _ h01.symm, hx, hD, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow]
    push_cast; ring
  have hDne : D ≠ 0 := by
    have h := CChannel.pivA_det_topLeft_ne_zero U c (Rqc.PowerSums.abs_le_eps c) hε 2 (by omega)
    have e0 : (Fin.castLE (by omega : 2 ≤ k + 3) (0 : Fin 2)) = 0 := by ext; simp
    have e1 : (Fin.castLE (by omega : 2 ≤ k + 3) (1 : Fin 2)) = 1 := by ext; simp
    rw [← Rqc.pivA_topLeft_one_add, Matrix.det_fin_two] at h
    simp only [Rqc.topLeft, e0, e1] at h
    rw [hdet] at h
    exact_mod_cast h
  have hp2 : Rate.piv c 2 (by omega) U = 1 + e - D⁻¹ * ((1 + b) * ‖y‖ ^ 2 + (1 + a) * ‖z‖ ^ 2
      - 2 * (x * z * star y).re) := by
    have m00 : (1 + CChannel.pivCt U c) 0 0 = ((1 + a : ℝ) : ℂ) := hMd 0
    have m11 : (1 + CChannel.pivCt U c) 1 1 = ((1 + b : ℝ) : ℂ) := hMd 1
    have m22 : (1 + CChannel.pivCt U c) 2 2 = ((1 + e : ℝ) : ℂ) := hMd 2
    have m01 : (1 + CChannel.pivCt U c) 0 1 = x := hMo _ _ h01
    have m10 : (1 + CChannel.pivCt U c) 1 0 = star x := (hMo _ _ h01.symm).trans hx
    have m02 : (1 + CChannel.pivCt U c) 0 2 = y := hMo _ _ h02
    have m12 : (1 + CChannel.pivCt U c) 1 2 = z := hMo _ _ h12
    unfold Rate.piv
    rw [os3_schurPivot_two, hdet, Ring.inverse_eq_inv', ← Complex.ofReal_inv, m00, m11, m22, m01, m10,
      m02, m12]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply, Complex.sub_im, Complex.add_im]
    ring
  rw [h2, hp2, hy]
  field_simp
  rw [hD]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

end algebra

/-! ## Lemma 5.1: degree-three partition values -/

section deg3

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

private theorem os3_int {d : ℕ} {f : UG d → ℝ} (hf : Continuous f) : Integrable f haarU :=
  CChannel.pivR_integrable_of_continuous hf

/-- `ζ₍₃₎ = E(1+u)³ = 1 + 3y + h₃` -/
theorem zeta3_val (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d) :
    zeta3 B = 1 + 3 * Rqc.DiagMoments.yP d (Setting.stepC B) + h3 d (Setting.stepC B) := by
  have hc0 := Setting.sum_stepC B htr
  rw [zeta3_eq_integral B (by omega)]
  set c := Setting.stepC B with hc
  set z0 : Fin d := ⟨0, by omega⟩
  have hpt : ∀ U : UG d, (1 + (Rqc.Cubic.Ct c U z0 z0).re) ^ 3
      = 1 + 3 * (Rqc.Cubic.Ct c U z0 z0).re + 3 * (Rqc.Cubic.Ct c U z0 z0).re ^ 2
        + (Rqc.Cubic.Ct c U z0 z0).re ^ 3 := fun U => by ring
  simp_rw [hpt]
  rw [integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int continuous_const) (os3_int (by fun_prop)), integral_const_mul,
    integral_const_mul, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag_sq hc0 (by omega), E_h3 hc0 hd]
  simp [Rqc.DiagMoments.yP]

/-- `ζ₍₂,₁₎ = E[(1+u)Δ₂] = 1 − 3κ/d² − p₃/(d(d²−1))` -/
theorem zeta21_val (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) :
    zeta21 B = 1 - 3 * Rqc.PowerSums.κ d (Setting.stepC B) / (d : ℝ) ^ 2
      - Rqc.PowerSums.p (Setting.stepC B) 3 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  have hc0 := Setting.sum_stepC B htr
  rw [zeta21_eq_integral B (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  set c := Setting.stepC B with hc
  have hpt : ∀ U : UG (k + 3), (1 + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 2
        * Rate.piv c 1 (by omega) U
      = 1 + (2 * (Rqc.Cubic.Ct c U 0 0).re + ((Rqc.Cubic.Ct c U 0 0).re ^ 2
        + ((Rqc.Cubic.Ct c U 1 1).re + (2 * ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re)
        + ((Rqc.Cubic.Ct c U 0 0).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re
        - (‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 + (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2)))))) := by
    intro U
    have h2 := piv_prod_two c U hε
    rw [piv_zero] at h2
    change (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2 * Rate.piv c 1 (by omega) U = _
    rw [pow_two, mul_assoc, h2]
    ring
  simp_rw [hpt]
  have h01 : (0 : Fin (k + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [integral_add (os3_int continuous_const) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_sub (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_const_mul, integral_const_mul, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0,
    Rqc.Cubic.E_diag_sq hc0 (by omega), E_uw hc0 (by omega) h01, E_k3 hc0 (by omega) h01,
    E_offdiag hc0 (by omega) h01, E_g3 hc0 (by omega) h01]
  have hD3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
  have h1 : ((k + 3 : ℕ) : ℝ) - 1 ≠ 0 := by intro h; linarith
  have h1' : ((k + 3 : ℕ) : ℝ) + 1 ≠ 0 := by intro h; linarith
  have h2' : ((k + 3 : ℕ) : ℝ) + 2 ≠ 0 := by intro h; linarith
  have hsq : ((k + 3 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h0 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by intro h; linarith
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, Rqc.PowerSums.κ, omg, k3, h3,
    g3]
  field_simp
  ring

/-- `ζ₍₁³₎ = E Δ₃ = 1 − 3κ(d+1)/d² + 2p₃/(d(d−1)(d−2))` (`piv_prod_three`, `E_det3`) -/
theorem zeta111_val (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) :
    zeta111 B = 1 - 3 * Rqc.PowerSums.κ d (Setting.stepC B) * ((d : ℝ) + 1) / (d : ℝ) ^ 2
      + 2 * Rqc.PowerSums.p (Setting.stepC B) 3 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
  have hc0 := Setting.sum_stepC B htr
  rw [zeta111_eq_integral B (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  set c := Setting.stepC B with hc
  have hpt : ∀ U : UG (k + 3), (1 + (Rqc.Cubic.Ct c U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * Rate.piv c 1 (by omega) U * Rate.piv c 2 (by omega) U
      = 1 + ((Rqc.Cubic.Ct c U 0 0).re + (Rqc.Cubic.Ct c U 1 1).re + (Rqc.Cubic.Ct c U 2 2).re)
        + ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2
          + (Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 2 2).re - ‖Rqc.Cubic.Ct c U 0 2‖ ^ 2
          + (Rqc.Cubic.Ct c U 1 1).re * (Rqc.Cubic.Ct c U 2 2).re - ‖Rqc.Cubic.Ct c U 1 2‖ ^ 2)
        + det3 c U := by
    intro U
    rw [← piv_prod_three c U hε, piv_zero]
    rfl
  simp_rw [hpt]
  have h01 : (0 : Fin (k + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have h02 : (0 : Fin (k + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_two] at this; omega
  have h12 : (1 : Fin (k + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h
    simp only [Fin.val_one, Fin.val_two] at this; omega
  have hdc : Continuous (det3 c) := by unfold det3; fun_prop
  rw [integral_add (os3_int (by fun_prop)) (os3_int hdc),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int continuous_const) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_sub (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_sub (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_add (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    integral_sub (os3_int (by fun_prop)) (os3_int (by fun_prop)),
    Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0,
    E_uw hc0 (by omega) h01, E_uw hc0 (by omega) h02, E_uw hc0 (by omega) h12,
    E_offdiag hc0 (by omega) h01, E_offdiag hc0 (by omega) h02, E_offdiag hc0 (by omega) h12,
    E_det3 hc0]
  have hD3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
  have h1 : ((k + 3 : ℕ) : ℝ) - 1 ≠ 0 := by intro h; linarith
  have h1' : ((k + 3 : ℕ) : ℝ) + 1 ≠ 0 := by intro h; linarith
  have h2' : ((k + 3 : ℕ) : ℝ) - 2 ≠ 0 := by intro h; linarith
  have hsq : ((k + 3 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have h0 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by intro h; linarith
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, Rqc.PowerSums.κ, omg]
  field_simp
  ring

/-- `ζ_λ = 1 + κΛ(λ) + e_λ` with `|e₍₃₎| ≤ 2qκ/d²`, `|e₍₂,₁₎| ≤ qκ/d²`, `|e₍₁³₎| ≤ 2qκ(d+1)/(d²(d−2))`
(l. 470–471; the note has `=` for the last two) -/
theorem zeta_deg3_err (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) < 1) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) :
    |zeta3 B - (1 + Rqc.PowerSums.κ d (Setting.stepC B) * Lam3 d)|
        ≤ 2 * qq (Setting.stepC B) * Rqc.PowerSums.κ d (Setting.stepC B) / (d : ℝ) ^ 2
      ∧ |zeta21 B - (1 + Rqc.PowerSums.κ d (Setting.stepC B) * Lam21 d)|
        ≤ qq (Setting.stepC B) * Rqc.PowerSums.κ d (Setting.stepC B) / (d : ℝ) ^ 2
      ∧ |zeta111 B - (1 + Rqc.PowerSums.κ d (Setting.stepC B) * Lam111 d)|
        ≤ 2 * qq (Setting.stepC B) * Rqc.PowerSums.κ d (Setting.stepC B) * ((d : ℝ) + 1)
            / ((d : ℝ) ^ 2 * ((d : ℝ) - 2)) := by
  rw [zeta3_val B htr hd, zeta21_val B htr hd hε, zeta111_val B htr hd hε]
  set c := Setting.stepC B
  have hD3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hsq : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hq : qq c * Rqc.PowerSums.p c 2 = |Rqc.PowerSums.p c 3| := by
    unfold qq; field_simp
  have hκ : Rqc.PowerSums.κ d c = (d : ℝ) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := rfl
  have hq0 : 0 ≤ qq c := div_nonneg (abs_nonneg _) hp2.le
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d c := by rw [hκ]; positivity
  obtain ⟨-, hh3, -⟩ := abs_deg3_le (c := c) hd hp2
  refine ⟨?_, ?_, ?_⟩
  · have e : 1 + 3 * Rqc.DiagMoments.yP d c + h3 d c - (1 + Rqc.PowerSums.κ d c * Lam3 d) = h3 d c := by
      simp only [Rqc.DiagMoments.yP, Lam3, hκ]; field_simp; ring
    rw [e]
    refine hh3.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ qq c * Rqc.PowerSums.κ d c := mul_nonneg hq0 hκ0
    nlinarith
  · have e : 1 - 3 * Rqc.PowerSums.κ d c / (d : ℝ) ^ 2 - Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))
        - (1 + Rqc.PowerSums.κ d c * Lam21 d) = -(Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
      simp only [Lam21]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) * ((d : ℝ) ^ 2 - 1)),
      ← hq, hκ]
    apply le_of_eq
    field_simp
  · have e : 1 - 3 * Rqc.PowerSums.κ d c * ((d : ℝ) + 1) / (d : ℝ) ^ 2
          + 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2))
        - (1 + Rqc.PowerSums.κ d c * Lam111 d) = 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) := by
      simp only [Lam111]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)),
      abs_two, ← hq, hκ]
    apply le_of_eq
    have : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

end deg3

/-! ## Lemma 5.2: bulk labels -/

section bulk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `Ψ^{(2)}_m − ζ_m = λ₂ + e^{(2)}_m`, `λ₂ = κ(d−3)/d²`, `|e^{(2)}_m| ≤ 2|g₃| + |k₃| + 3ε'ω(m−1)`
(`3 ≤ m ≤ d`, note's 1-indexed `m`; l. 495–497: `E[ux_m]` from `Rate.P3`, `E[u²x_m]` via the pivot
identity `CChannel.pivA_pivot_identity`) -/
theorem bulk2 (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (m : ℕ) (hm : 3 ≤ m) (hmd : m ≤ d) :
    |Psi2 B m - OneStep.zeta B m - Rqc.PowerSums.κ d (Setting.stepC B) * ((d : ℝ) - 3) / (d : ℝ) ^ 2|
      ≤ 2 * |g3 d (Setting.stepC B)| + |k3 d (Setting.stepC B)|
        + 3 * epsP (Setting.stepC B) * omg d (Setting.stepC B) * ((m : ℝ) - 1) := by
  have hc0 := Setting.sum_stepC B htr
  rw [Psi2_eq_integral B m (by omega) hmd, Rate.zeta_eq_integral B m (by omega) hmd]
  have h := bulk2_core hc0 hd (by linarith) (m - 1) (by omega) (by omega)
  rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h

/-- `Ψ^{(11)}_m − ζ_m = λ₁₁ + e^{(11)}_m`, `λ₁₁ = −κ(d+3)/d²`,
`|e^{(11)}_m| ≤ 2|g₃| + |k₁₁₁| + |l₃| + 3ε'ω(m−1)` (`4 ≤ m ≤ d`; l. 498–501: `Δ₂ − 1 = u + w + (uw − |c|²)`,
`E[wx_m] = E[ux_m]` by the transposition `0 ↔ 1`, `E[(uw−|c|²)C̃_mm] = k₁₁₁ − l₃`) -/
theorem bulk11 (htr : (Setting.stepMat B).trace.re = d) (hd : 4 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (m : ℕ) (hm : 4 ≤ m) (hmd : m ≤ d) :
    |Psi11 B m - OneStep.zeta B m + Rqc.PowerSums.κ d (Setting.stepC B) * ((d : ℝ) + 3) / (d : ℝ) ^ 2|
      ≤ 2 * |g3 d (Setting.stepC B)| + |k111 d (Setting.stepC B)| + |l3 d (Setting.stepC B)|
        + 3 * epsP (Setting.stepC B) * omg d (Setting.stepC B) * ((m : ℝ) - 1) := by
  have hc0 := Setting.sum_stepC B htr
  rw [Psi11_eq_integral B m (by omega) hmd, Rate.zeta_eq_integral B m (by omega) hmd]
  have h := bulk11_core hc0 (by omega) (by linarith) (m - 1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hpt : ∀ U : UG (k + 3), (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * Rate.piv (Setting.stepC B) 1 (by omega) U
      = (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
          * (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨1, by omega⟩ ⟨1, by omega⟩).re)
        - ‖Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨1, by omega⟩‖ ^ 2 := fun U => by
    have h2 := piv_prod_two (Setting.stepC B) U (by linarith)
    rw [piv_zero] at h2
    exact h2
  simp_rw [hpt]
  exact h

end bulk

end Rate2
