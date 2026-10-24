import ExactEntropy.OneStep.Pivots
import ExactEntropy.Setting
import ExactEntropy.OneStep.PivotAlgebra
import RqcLean.Spectral.PartitionPivots
import RqcLean.Matrix.Cholesky
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments
import RqcLean.Haar.Twirl3

/-!
# Rate note 2, §5: the degree-three partition values `ζ₍₃₎, ζ₍₂,₁₎, ζ₍₁³₎` of the step operator

For the step matrix `A = Setting.stepMat B` the values `ζ_μ = ψ_{δ+μ}(A)` (`Rqc.Spectral.psi`) at the
degree-three partitions `μ = (3), (2,1), (1³)`, as pivot integrals and in closed form. Notation (l. 451–457):
`U` Haar, `C̃ = UCU†`, `u = C̃₀₀`, `w = C̃₁₁`, `c = C̃₀₁` (0-indexed), pivots `π_m = OneStep.piv c m` of
`I + C̃`; `y = Rqc.DiagMoments.yP = κ(d−1)/d²`.

* the definitions `zeta3`, `zeta21`, `zeta111`;
* pivot forms: `zeta3_eq_integral` (`ζ₍₃₎ = E(1+u)³`), `zeta21_eq_integral` (`ζ₍₂,₁₎ = E[(1+u)²π₁]`),
  `zeta111_eq_integral` (`ζ₍₁³₎ = E[(1+u)π₁π₂]`), from the core pivot forms of
  `Rqc.Spectral.psi_labM2_eq` … (`RqcLean/Spectral/PartitionPivots`);
* pivot algebra: `piv_zero` (`π₀ = 1 + u`), `piv_prod_two` (`π₀π₁ = Δ₂ = (1+u)(1+w) − |c|²`),
  `piv_prod_three` (`π₀π₁π₂ = Δ₃ = 1 + Σ C̃_ii + Σ_{i<j}(C̃_iiC̃_jj − |C̃_ij|²) + det C̃_{[3]}`);
* **Lemma 5.1** (`lem:deg3`): `zeta3_val`, `zeta21_val`, `zeta111_val` (the error form `zeta_deg3_err` is in
  `EntropyRates/Coefficient/BulkLabels`).

These are the values the variance moments (`Variance/Moments`) need from the rate notes; they depend only
on `OneStep/Pivots` and the core, not on the covariance and coefficient files of the leaf.
-/

open Rqc.DiagMoments (E_det3 E_g3 E_h3 E_k3 E_offdiag E_uw det3 g3 h3 k111 k3 l3 omg)
open MeasureTheory Matrix Rqc Real

open Rqc.Spectral (labM2_zero_one labM2_one_one labM11_two_one psi_labM2_eq psi_labM2_zero_eq psi_labM11_eq)

noncomputable section

namespace OneStep

section bridges

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `ζ_{(3)} = ψ_{δ+(3)}(A)` -/
def zeta3 : ℝ := Rqc.Spectral.psi (Rqc.partLabel d [3]) (Setting.stepMat B)

/-- `ζ_{(2,1)} = ψ_{δ+(2,1)}(A)` -/
def zeta21 : ℝ := Rqc.Spectral.psi (Rqc.partLabel d [2, 1]) (Setting.stepMat B)

/-- `ζ_{(1³)} = ψ_{δ+(1,1,1)}(A)` -/
def zeta111 : ℝ := Rqc.Spectral.psi (Rqc.partLabel d [1, 1, 1]) (Setting.stepMat B)

theorem zeta3_eq_integral (hd : 1 ≤ d) :
    zeta3 B = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 3
      ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  unfold zeta3
  rw [← labM2_zero_one, Setting.psi_stepMat, psi_labM2_zero_eq]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  dsimp only
  rw [OneStep.pivots_zero_stepEig, show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem zeta21_eq_integral (hd : 2 ≤ d) :
    zeta21 B = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 2
        * OneStep.piv (Setting.stepC B) 1 (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  unfold zeta21
  rw [← labM2_one_one, Setting.psi_stepMat, psi_labM2_eq _ _ (by simp)]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [OneStep.pivots_zero_stepEig, OneStep.cj_stepEig]
  rfl

theorem zeta111_eq_integral (hd : 3 ≤ d) :
    zeta111 B = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * OneStep.piv (Setting.stepC B) 1 (by omega) U * OneStep.piv (Setting.stepC B) 2 (by omega) U
      ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  unfold zeta111
  rw [← labM11_two_one, Setting.psi_stepMat, psi_labM11_eq _ _ (by show 2 ≤ 2 % (k + 3); rw [Nat.mod_eq_of_lt (by omega)])]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [OneStep.pivots_zero_stepEig, OneStep.cj_stepEig]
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

variable {k : ℕ} (c : Fin (k + 3) → ℝ) (U : UG (k + 3))

theorem piv_zero : OneStep.piv c 0 (by omega) U = 1 + (Rqc.Cubic.Ct c U 0 0).re := by
  simp [OneStep.piv, Rqc.schurPivot, dotProduct, OneStep.pivCt, Rqc.Cubic.Ct, Rqc.Cubic.Dm]

/-- `1 + u > 0` for `ε < 1` -/
private theorem os3_one_add_u_pos {d : ℕ} (c : Fin d → ℝ) (U : UG d) (hε : Rqc.PowerSums.ε c < 1)
    (j : Fin d) : 0 < 1 + (Rqc.Cubic.Ct c U j j).re := by
  have := OneStep.pivA_diag_re_le U c (Rqc.PowerSums.abs_le_eps c) j
  have h := (abs_le.1 this).1
  change 0 < 1 + (OneStep.pivCt U c j j).re
  linarith

/-- `Δ₂ = π₀π₁ = (1+u)(1+w) − |c|²` (so `(1+u)x₁ = w + uw − |c|²`, l. 525) -/
theorem piv_prod_two (hε : Rqc.PowerSums.ε c < 1) :
    OneStep.piv c 0 (by omega) U * OneStep.piv c 1 (by omega) U
      = (1 + (Rqc.Cubic.Ct c U 0 0).re) * (1 + (Rqc.Cubic.Ct c U 1 1).re)
        - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 := by
  have hu := os3_one_add_u_pos c U hε 0
  rw [piv_zero, OneStep.piv_one]
  field_simp

/-- `Δ₃ = π₀π₁π₂ = 1 + Σ_{i<3} C̃_ii + Σ_{i<j<3}(C̃_iiC̃_jj − |C̃_ij|²) + det C̃_{[3]}` (l. 476) -/
theorem piv_prod_three (hε : Rqc.PowerSums.ε c < 1) :
    OneStep.piv c 0 (by omega) U * OneStep.piv c 1 (by omega) U * OneStep.piv c 2 (by omega) U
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
  have hMd : ∀ i : Fin (k + 3), (1 + OneStep.pivCt U c) i i
      = ((1 + (Rqc.Cubic.Ct c U i i).re : ℝ) : ℂ) := fun i => by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Complex.ofReal_add, Complex.ofReal_one,
      Rqc.Cubic.Ct_diag_real]
  have hMo : ∀ i j : Fin (k + 3), i ≠ j → (1 + OneStep.pivCt U c) i j = Rqc.Cubic.Ct c U i j :=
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
  have hdet : (1 + OneStep.pivCt U c) 0 0 * (1 + OneStep.pivCt U c) 1 1
      - (1 + OneStep.pivCt U c) 0 1 * (1 + OneStep.pivCt U c) 1 0 = ((D : ℝ) : ℂ) := by
    rw [hMd, hMd, hMo _ _ h01, hMo _ _ h01.symm, hx, hD, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow]
    push_cast; ring
  have hDne : D ≠ 0 := by
    have h := OneStep.pivA_det_topLeft_ne_zero U c (Rqc.PowerSums.abs_le_eps c) hε 2 (by omega)
    have e0 : (Fin.castLE (by omega : 2 ≤ k + 3) (0 : Fin 2)) = 0 := by ext; simp
    have e1 : (Fin.castLE (by omega : 2 ≤ k + 3) (1 : Fin 2)) = 1 := by ext; simp
    rw [← Rqc.topLeft_one_add, Matrix.det_fin_two] at h
    simp only [Rqc.topLeft, e0, e1] at h
    rw [hdet] at h
    exact_mod_cast h
  have hp2 : OneStep.piv c 2 (by omega) U = 1 + e - D⁻¹ * ((1 + b) * ‖y‖ ^ 2 + (1 + a) * ‖z‖ ^ 2
      - 2 * (x * z * star y).re) := by
    have m00 : (1 + OneStep.pivCt U c) 0 0 = ((1 + a : ℝ) : ℂ) := hMd 0
    have m11 : (1 + OneStep.pivCt U c) 1 1 = ((1 + b : ℝ) : ℂ) := hMd 1
    have m22 : (1 + OneStep.pivCt U c) 2 2 = ((1 + e : ℝ) : ℂ) := hMd 2
    have m01 : (1 + OneStep.pivCt U c) 0 1 = x := hMo _ _ h01
    have m10 : (1 + OneStep.pivCt U c) 1 0 = star x := (hMo _ _ h01.symm).trans hx
    have m02 : (1 + OneStep.pivCt U c) 0 2 = y := hMo _ _ h02
    have m12 : (1 + OneStep.pivCt U c) 1 2 = z := hMo _ _ h12
    unfold OneStep.piv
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
  rw [integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ continuous_const) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)), integral_const_mul,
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
        * OneStep.piv c 1 (by omega) U
      = 1 + (2 * (Rqc.Cubic.Ct c U 0 0).re + ((Rqc.Cubic.Ct c U 0 0).re ^ 2
        + ((Rqc.Cubic.Ct c U 1 1).re + (2 * ((Rqc.Cubic.Ct c U 0 0).re * (Rqc.Cubic.Ct c U 1 1).re)
        + ((Rqc.Cubic.Ct c U 0 0).re ^ 2 * (Rqc.Cubic.Ct c U 1 1).re
        - (‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 + (Rqc.Cubic.Ct c U 0 0).re * ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2)))))) := by
    intro U
    have h2 := piv_prod_two c U hε
    rw [piv_zero] at h2
    change (1 + (Rqc.Cubic.Ct c U 0 0).re) ^ 2 * OneStep.piv c 1 (by omega) U = _
    rw [pow_two, mul_assoc, h2]
    ring
  simp_rw [hpt]
  have h01 : (0 : Fin (k + 3)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [integral_add (Rqc.integrable_haarU_of_continuous _ continuous_const) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_sub (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_const_mul, integral_const_mul, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0,
    Rqc.Cubic.E_diag_sq hc0 (by omega), E_uw hc0 (by omega) h01, E_k3 hc0 (by omega) h01,
    E_offdiag hc0 (by omega) h01, E_g3 hc0 (by omega) h01]
  have hD3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
  have h1 : ((k + 3 : ℕ) : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hsq : ((k + 3 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by intro h; nlinarith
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
        * OneStep.piv c 1 (by omega) U * OneStep.piv c 2 (by omega) U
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
  rw [integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ hdc),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ continuous_const) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_sub (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_sub (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_add (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    integral_sub (Rqc.integrable_haarU_of_continuous _ (by fun_prop)) (Rqc.integrable_haarU_of_continuous _ (by fun_prop)),
    Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0, Rqc.Cubic.E_diag hc0,
    E_uw hc0 (by omega) h01, E_uw hc0 (by omega) h02, E_uw hc0 (by omega) h12,
    E_offdiag hc0 (by omega) h01, E_offdiag hc0 (by omega) h02, E_offdiag hc0 (by omega) h12,
    E_det3 hc0]
  have hD3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul, Rqc.PowerSums.κ, omg]
  field_simp
  ring

end deg3

end OneStep
