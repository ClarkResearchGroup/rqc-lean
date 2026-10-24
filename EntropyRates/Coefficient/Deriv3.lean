import EntropyRates.Coefficient.Deriv3Haar
import ExactEntropy.OneStep.Pivots
import RqcLean.Matrix.Cholesky
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels
import RqcLean.Spectral.PartitionPivots
import RqcLean.Spectral.PowerSums
import RqcLean.Spectral.Psi
import RqcLean.Haar.DiagMoments
import RqcLean.Haar.Twirl3

/-!
# Rate note 2, §5: derivative values and the label `e₁ + 2e₂` (`lem:deriv`, l. 510–582)

For `d = k + 3`, `c = stepC B`, `u = C̃₀₀`, `π_m = OneStep.piv c m`:
* `PhiA = E[(1+u)³ log(1+u)]` (`Φ_a`, label `δ + (n+2)e₁`), `PhiB = E[(1+u)² π₁ log π₁]` (`Φ_b`,
  `δ + 2e₁ + ne₂`), `PhiC = E[(1+u)² π₁ log(1+u)]` (`Φ_c`, `δ + (n+1)e₁ + e₂`),
  `PhiD = E[(1+u) π₁ π₂ log π₂]` (`Φ_d`, `δ + e₁ + e₂ + ne₃`), and `Ψ_e = Psi11 B 2 = E[(1+u)π₁²]`;
* `hasDerivAt_PhiA … PhiD`: these are the `n`-derivatives at `1` (from `Rqc.Spectral.hasDerivAt_psi_shift_gen`
  or the pivot forms `psi_labM2_eq` …, plus `Setting.psi_stepMat`; template `Covariance.hasDerivAt_Psi2'`);
* **Lemma 5.3**: `PhiA_bound … PsiE_bound` (third-order expansions with `ε²ω` remainders) and
  `brackets_le` (the bracketed third-order terms are `≤ 3.67, 2.6, 1.87, 4.9, 1.9` times `qκ/d²`).

Proofs: the derivatives from `Rqc.Spectral.hasDerivAt_psi_shift_gen` (the pivot transform at `n = 1` is
evaluated with `d3_prod`); the bounds of Lemma 5.3 are `Deriv3Haar.d3_asmA … d3_asmE` (pointwise Taylor
bounds of `Deriv3Scalar` integrated against the Haar moments); `Ψ_e = E[(1+u)π₁²]` via
`Rqc.Spectral.psi_labM11_one_eq`.

`κℓ_•` are the Brownian values `Rqc.PowerSums.κ * ellA D` etc. (`κℓ_a = 5y/2`).
-/

open Rqc.DiagMoments (g3 h3 k3 omg)
open MeasureTheory Matrix Rqc Real
open Rqc.Spherical (staircase shift)
open Rqc.Spectral (lab2 lab11 labM2 labM11 psi_labM11_one_eq)

noncomputable section

namespace Coefficient

variable {k : ℕ} (B : Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ)

/-- `Φ_a = E[π₀³ log π₀] = E[(1+u)³ log(1+u)]` -/
def PhiA : ℝ :=
  ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re) ^ 3
    * Real.log (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re) ∂haarU

/-- `Φ_b = E[π₀² π₁ log π₁]` -/
def PhiB : ℝ :=
  ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re) ^ 2
    * (OneStep.piv (Setting.stepC B) 1 (by omega) U * Real.log (OneStep.piv (Setting.stepC B) 1 (by omega) U))
    ∂haarU

/-- `Φ_c = E[π₀² π₁ log π₀]` -/
def PhiC : ℝ :=
  ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re) ^ 2 * OneStep.piv (Setting.stepC B) 1 (by omega) U
    * Real.log (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re) ∂haarU

/-- `Φ_d = E[π₀ π₁ π₂ log π₂]` -/
def PhiD : ℝ :=
  ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re) * OneStep.piv (Setting.stepC B) 1 (by omega) U
    * (OneStep.piv (Setting.stepC B) 2 (by omega) U * Real.log (OneStep.piv (Setting.stepC B) 2 (by omega) U))
    ∂haarU

/-! ## The `n`-derivatives -/

/-- the product over `Fin (k+3)` of `p_i^{e_i}` when `e_i = 0` for `i ≥ 3` -/
private theorem d3_prod (p e : Fin (k + 3) → ℝ) (he : ∀ i : Fin (k + 3), 3 ≤ (i : ℕ) → e i = 0) :
    ∏ i, p i ^ e i = p 0 ^ e 0 * p 1 ^ e 1 * p 2 ^ e 2 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Finset.prod_eq_one (fun i _ => by rw [he _ (by simp), Real.rpow_zero])]
  simp only [mul_one, ← mul_assoc]
  rfl

private theorem d3_exp_A (i : Fin (k + 3)) :
    shift (lab2 (k + 3)) 1 0 i - staircase (k + 3) i
      = (if (i : ℕ) = 0 then 3 else 0) := by
  simp only [shift, lab2, Rqc.partLabel]
  rcases i with ⟨_ | _ | i, hi⟩ <;> simp [Fin.ext_iff]
  all_goals ring

private theorem d3_exp_B (i : Fin (k + 3)) :
    shift (lab2 (k + 3)) 1 1 i - staircase (k + 3) i
      = (if (i : ℕ) = 0 then 2 else if (i : ℕ) = 1 then 1 else 0) := by
  simp only [shift, lab2, Rqc.partLabel]
  rcases i with ⟨_ | _ | i, hi⟩ <;> simp [Fin.ext_iff]

private theorem d3_exp_C (i : Fin (k + 3)) :
    shift (lab11 (k + 3)) 1 0 i - staircase (k + 3) i
      = (if (i : ℕ) = 0 then 2 else if (i : ℕ) = 1 then 1 else 0) := by
  simp only [shift, lab11, Rqc.partLabel]
  rcases i with ⟨_ | _ | i, hi⟩ <;> simp [Fin.ext_iff]
  all_goals ring

private theorem d3_exp_D (i : Fin (k + 3)) :
    shift (lab11 (k + 3)) 1 2 i - staircase (k + 3) i
      = (if (i : ℕ) ≤ 2 then 1 else 0) := by
  simp only [shift, lab11, Rqc.partLabel]
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;>
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < k + 3)]

/-- pivots of `V diag(y_A) V†`: `π₀ = 1 + u`, `π_m = OneStep.piv` -/
private theorem d3_piv_zero (V : UG (k + 3)) :
    Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) 0
      = 1 + (Rqc.Cubic.Ct (Setting.stepC B) V 0 0).re :=
  OneStep.pivots_zero_stepEig B V

private theorem d3_piv_m (V : UG (k + 3)) (m : ℕ) (hm : m < k + 3) :
    Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) ⟨m, hm⟩
      = OneStep.piv (Setting.stepC B) m hm V := by
  have hdiag : (diagonal fun i => (Setting.stepEig B i : ℂ))
      = diagonal fun i => ((1 + Setting.stepC B i : ℝ) : ℂ) := by
    congr 1; funext i; simp [Setting.stepC]
  rw [hdiag, OneStep.pivA_cj_one_add]
  rfl

private theorem d3_setup (hB : IsUnit B.det) (α : Fin (k + 3) → ℝ) (m : Fin (k + 3)) :
    HasDerivAt (fun n => Rqc.Spectral.psi (shift α n m) (Setting.stepMat B))
      (∫ V, (∏ i, Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) i
          ^ (shift α 1 m i - staircase (k + 3) i))
        * Real.log (Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) m) ∂haarU) 1 := by
  have h := Rqc.Spectral.hasDerivAt_psi_shift_gen (Rqc.Spectral.diagonal_posDef (Setting.stepEig_pos B hB)) α m 1
  have e : (fun n => Rqc.Spectral.psi (shift α n m) (Setting.stepMat B))
      = fun n => Rqc.Spectral.psi (shift α n m) (diagonal fun i => (Setting.stepEig B i : ℂ)) :=
    funext fun n => Setting.psi_stepMat B _
  rw [e]
  exact h

theorem hasDerivAt_PhiA (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labM2 (k + 3) 0 n) (Setting.stepMat B)) (PhiA B) 1 := by
  convert d3_setup B hB (lab2 (k + 3)) 0 using 1
  · rfl
  unfold PhiA
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [d3_exp_A]
  rw [d3_prod _ _ (fun i hi => by rw [ite_eq_right (by omega)])]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ite_true, one_ne_zero, OfNat.ofNat_ne_zero,
    ite_false, Real.rpow_zero, mul_one, d3_piv_zero]
  norm_num

theorem hasDerivAt_PhiB (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labM2 (k + 3) 1 n) (Setting.stepMat B)) (PhiB B) 1 := by
  convert d3_setup B hB (lab2 (k + 3)) 1 using 1
  · rfl
  unfold PhiB
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [d3_exp_B]
  rw [d3_prod _ _ (fun i hi => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
  have h1 := d3_piv_m B V 1 (by omega)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ite_true, one_ne_zero, OfNat.ofNat_ne_zero,
    ite_false, d3_piv_zero, Real.rpow_one]
  rw [show (1 : Fin (k + 3)) = ⟨1, by omega⟩ from rfl, h1]
  norm_num
  ring

theorem hasDerivAt_PhiC (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labM11 (k + 3) 0 n) (Setting.stepMat B)) (PhiC B) 1 := by
  convert d3_setup B hB (lab11 (k + 3)) 0 using 1
  · rfl
  unfold PhiC
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [d3_exp_C]
  rw [d3_prod _ _ (fun i hi => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
  have h1 := d3_piv_m B V 1 (by omega)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ite_true, one_ne_zero, OfNat.ofNat_ne_zero,
    ite_false, d3_piv_zero, Real.rpow_one]
  rw [show (1 : Fin (k + 3)) = ⟨1, by omega⟩ from rfl, h1]
  norm_num

theorem hasDerivAt_PhiD (hB : IsUnit B.det) :
    HasDerivAt (fun n => Rqc.Spectral.psi (labM11 (k + 3) 2 n) (Setting.stepMat B)) (PhiD B) 1 := by
  convert d3_setup B hB (lab11 (k + 3)) 2 using 1
  · rfl
  unfold PhiD
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [d3_exp_D]
  rw [d3_prod _ _ (fun i hi => by rw [ite_eq_right (by omega)])]
  have h1 := d3_piv_m B V 1 (by omega)
  have h2 := d3_piv_m B V 2 (by omega)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Real.rpow_one, d3_piv_zero,
    Nat.zero_le, Nat.one_le_ofNat, le_refl, ite_true]
  rw [show (1 : Fin (k + 3)) = ⟨1, by omega⟩ from rfl, h1,
    show (2 : Fin (k + 3)) = ⟨2, by omega⟩ from rfl, h2]
  ring

/-! ## Lemma 5.3 -/

section bounds

variable (htr : (Setting.stepMat B).trace.re = (k + 3 : ℕ)) (hd : 16 ≤ k + 3)
  (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
include htr hd hε hp2

omit hd hp2 in
/-- `Φ_a = κℓ_a + (11/6)h₃ + r_a`, `0 ≤ r_a ≤ ε²y/(4(1−ε))` (l. 529–530:
`(1+u)³log(1+u) = u + (5/2)u² + (11/6)u³ + R`, `R'''' = 6/(1+u)`) -/
theorem PhiA_bound :
    0 ≤ PhiA B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * ellA ((k + 3 : ℕ) : ℝ)
        - 11 / 6 * h3 (k + 3) (Setting.stepC B)
      ∧ PhiA B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * ellA ((k + 3 : ℕ) : ℝ)
          - 11 / 6 * h3 (k + 3) (Setting.stepC B)
        ≤ Rqc.PowerSums.ε (Setting.stepC B) ^ 2 / (4 * (1 - Rqc.PowerSums.ε (Setting.stepC B)))
          * Rqc.DiagMoments.yP (k + 3) (Setting.stepC B) := by
  unfold PhiA
  exact d3_asmA (Setting.stepC B) (Setting.sum_stepC B htr) hε

omit hd hp2 in
/-- `Φ_b = κℓ_b + (−2g₃ + 2k₃ − h₃/6) + r_b`, `|r_b| ≤ 2.5ε²ω` (l. 532–538) -/
theorem PhiB_bound :
    |PhiB B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * ellB ((k + 3 : ℕ) : ℝ)
        - (-2 * g3 (k + 3) (Setting.stepC B) + 2 * k3 (k + 3) (Setting.stepC B)
          - h3 (k + 3) (Setting.stepC B) / 6)|
      ≤ 2.5 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 * omg (k + 3) (Setting.stepC B) := by
  unfold PhiB
  exact d3_asmB (Setting.stepC B) (Setting.sum_stepC B htr) hε

omit hd hp2 in
/-- `Φ_c = κℓ_c + (h₃/3 + (3/2)k₃ − g₃) + r_c`, `|r_c| ≤ 0.93ε²ω` (l. 540–544) -/
theorem PhiC_bound :
    |PhiC B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * ellC ((k + 3 : ℕ) : ℝ)
        - (h3 (k + 3) (Setting.stepC B) / 3 + 3 / 2 * k3 (k + 3) (Setting.stepC B)
          - g3 (k + 3) (Setting.stepC B))|
      ≤ 0.93 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 * omg (k + 3) (Setting.stepC B) := by
  unfold PhiC
  exact d3_asmC (Setting.stepC B) (Setting.sum_stepC B htr) hε

omit hd hp2 in
/-- `Φ_d = κℓ_d + (2p₃/(d(d−1)(d−2)) + k₃ − 2g₃ − h₃/6) + r_d`, `|r_d| ≤ 9.9ε²ω` (l. 546–568) -/
theorem PhiD_bound :
    |PhiD B - Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * ellD ((k + 3 : ℕ) : ℝ)
        - (2 * Rqc.PowerSums.p (Setting.stepC B) 3
            / (((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) * (((k + 3 : ℕ) : ℝ) - 2))
          + k3 (k + 3) (Setting.stepC B) - 2 * g3 (k + 3) (Setting.stepC B)
          - h3 (k + 3) (Setting.stepC B) / 6)|
      ≤ 9.9 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 * omg (k + 3) (Setting.stepC B) := by
  unfold PhiD
  exact d3_asmD (Setting.stepC B) (Setting.sum_stepC B htr) hε

omit hp2 in
/-- `Ψ_e = 1 + κΛ(e₁+2e₂) + (k₃ − 2g₃) + r_e`, `|r_e| ≤ 7.4ε²ω` (l. 570–577) -/
theorem PsiE_bound :
    |Psi11 B 2 - (1 + Rqc.PowerSums.κ (k + 3) (Setting.stepC B) * LamE ((k + 3 : ℕ) : ℝ))
        - (k3 (k + 3) (Setting.stepC B) - 2 * g3 (k + 3) (Setting.stepC B))|
      ≤ 7.4 * Rqc.PowerSums.ε (Setting.stepC B) ^ 2 * omg (k + 3) (Setting.stepC B) := by
  have e1 : Psi11 B 2 = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U 0 0).re)
      * OneStep.piv (Setting.stepC B) 1 (by omega) U ^ 2 ∂haarU := by
    unfold Psi11
    rw [dite_eq_left (by omega)]
    rw [show (⟨2 - 1, by omega⟩ : Fin (k + 3)) = 1 from rfl, Setting.psi_stepMat,
      psi_labM11_one_eq (k := k + 1)]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    simp only
    rw [d3_piv_zero, show (1 : Fin (k + 3)) = ⟨1, by omega⟩ from rfl, d3_piv_m,
      show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1]
  exact d3_asmE (Setting.stepC B) (Setting.sum_stepC B htr) hε

end bounds

private theorem d3_abs_frac {P r N c : ℝ} (hN : 0 < N) (hr : |r| ≤ c) :
    |P * r / N| ≤ c * (|P| / N) := by
  rw [abs_div, abs_mul, abs_of_pos hN, mul_div_assoc', mul_comm c]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (abs_nonneg P)) hN.le

/-- the bracketed third-order terms of Lemma 5.3 (l. 519), `d ≥ 16`, `p₂ > 0` (scalar).
**Paper slip**: the note's `1.9` for `k₃ − 2g₃` holds only for `d ≤ 18`: `|k₃ − 2g₃|/(qκ/d²) =
2(d+1)/(d+2) ↑ 2`; stated with `2` (the only use, `δ_e ≤ ξ(2.2q/d + …)` in group (C), still holds). -/
theorem brackets_le {d : ℕ} (c : Fin d → ℝ) (hd : 16 ≤ d) (hp2 : 0 < Rqc.PowerSums.p c 2) :
    let e := qq c * Rqc.PowerSums.κ d c / (d : ℝ) ^ 2
    |11 / 6 * h3 d c| ≤ 3.67 * e
      ∧ |-2 * g3 d c + 2 * k3 d c - h3 d c / 6| ≤ 2.6 * e
      ∧ |h3 d c / 3 + 3 / 2 * k3 d c - g3 d c| ≤ 1.87 * e
      ∧ |2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2)) + k3 d c - 2 * g3 d c
          - h3 d c / 6| ≤ 4.9 * e
      ∧ |k3 d c - 2 * g3 d c| ≤ 2 * e := by
  intro e
  have hD : (16 : ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := (d : ℝ) with hDdef

  have hN : 0 < D * (D ^ 2 - 1) := by nlinarith
  have he : e = |Rqc.PowerSums.p c 3| / (D * (D ^ 2 - 1)) := by
    simp only [e, qq, Rqc.PowerSums.κ]; rw [← hDdef]
    have : D ^ 2 - 1 ≠ 0 := by nlinarith
    have : D ≠ 0 := by positivity
    field_simp
  have h1 : D - 1 ≠ 0 := by intro h; linarith
  have h1' : D + 1 ≠ 0 := by intro h; linarith
  have h2 : D - 2 ≠ 0 := by intro h; linarith
  have h2' : D + 2 ≠ 0 := by intro h; linarith
  have hD0 : D ≠ 0 := by intro h; linarith
  have hsq : D ^ 2 - 1 ≠ 0 := by nlinarith
  rw [he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : 11 / 6 * h3 d c = Rqc.PowerSums.p c 3 * (11 * (D - 1) / (3 * (D + 2))) / (D * (D ^ 2 - 1)) := by
      simp only [h3]; rw [← hDdef]; field_simp; ring
    rw [this]; refine d3_abs_frac hN ?_
    rw [abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  · have : -2 * g3 d c + 2 * k3 d c - h3 d c / 6 = Rqc.PowerSums.p c 3 * (-(7 * D + 11) / (3 * (D + 2)))
        / (D * (D ^ 2 - 1)) := by
      simp only [h3, g3, k3]; rw [← hDdef]; field_simp; ring
    rw [this]; refine d3_abs_frac hN ?_
    rw [abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  · have : h3 d c / 3 + 3 / 2 * k3 d c - g3 d c = Rqc.PowerSums.p c 3 * (-(D + 11) / (3 * (D + 2)))
        / (D * (D ^ 2 - 1)) := by
      simp only [h3, g3, k3]; rw [← hDdef]; field_simp; ring
    rw [this]; refine d3_abs_frac hN ?_
    rw [abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  · have : 2 * Rqc.PowerSums.p c 3 / (D * (D - 1) * (D - 2)) + k3 d c - 2 * g3 d c - h3 d c / 6
        = Rqc.PowerSums.p c 3 * (-(D ^ 2 - 27 * D - 22) / (3 * (D - 2) * (D + 2))) / (D * (D ^ 2 - 1)) := by
      simp only [h3, g3, k3]; rw [← hDdef]; field_simp; ring
    rw [this]; refine d3_abs_frac hN ?_
    have hpos : 0 < 3 * (D - 2) * (D + 2) := by nlinarith
    rw [abs_le]; constructor
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]; nlinarith
  · have : k3 d c - 2 * g3 d c = Rqc.PowerSums.p c 3 * (-(2 * (D + 1)) / (D + 2)) / (D * (D ^ 2 - 1)) := by
      simp only [h3, g3, k3]; rw [← hDdef]; field_simp; ring
    rw [this]; refine d3_abs_frac hN ?_
    rw [abs_le]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith

end Coefficient
