import EntropyRates.Coefficient.ExactT2
import ExactEntropy.OneStep.Zeta3
import RqcLean.Spectral.PartitionPivots
import EntropyRates.Coefficient.HaarMoments3
import EntropyRates.Coefficient.Bulk
import ExactEntropy.OneStep.Pivots
import RqcLean.Matrix.Cholesky
import RqcLean.Matrix.Pivot
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.DiagMoments
import RqcLean.Haar.Twirl3

/-!
# Rate note 2, §5: one step — pivot forms, degree-three error form, bulk labels (l. 449–508)

Notation (l. 451–457): `U` Haar, `C̃ = UCU†`, `u = C̃₀₀`, `w = C̃₁₁`, `c = C̃₀₁` (0-indexed), pivots
`π_m = OneStep.piv c m` of `I + C̃`, `x_m = π_m − 1`; `y = Rqc.DiagMoments.yP = κ(d−1)/d²`, `ω = κ/d`, `ε' = ε²/(1−ε)`.

* pivot forms on the step matrix: `Psi2_eq_integral` (`Ψ^{(2)}_m = E[(1+u)²π_{m−1}]`),
  `Psi11_eq_integral` (`Ψ^{(11)}_m = E[(1+u)π₁π_{m−1}]`, so `Ψ_e = E[(1+u)π₁²]`)
  (templates `Covariance.Psi_eq_integral`, `Rqc.Spectral.psi_labM2_eq`, …);
* **Lemma 5.1** (`lem:deg3`), error form: `zeta_deg3_err`; the pivot forms, the pivot algebra and the closed
  forms of `ζ₍₃₎, ζ₍₂,₁₎, ζ₍₁³₎` (`zeta3_eq_integral`, `piv_prod_three`, `zeta3_val`, …) are in
  `OneStep/Zeta3`;
* **Lemma 5.2** (`lem:bulk`): `bulk2`, `bulk11` (exact expansion to degree 3 with an `ε'ω(m−1)`
  remainder).

The Haar/pivot-form cores of `bulk2`, `bulk11` (`bulk2_core`, `bulk11_core`: column moments
`E[C̃_jj|b_k|²] = g₃ + (k−1)l₃`, the Schur remainders `|x − a + B| ≤ εB/(1−ε)`, `|x − a| ≤ B/(1−ε)`, and
`|uw − |c|²| ≤ ε²` from the column norms) are in `Coefficient/Bulk.lean`. The log forms `bulk2_theta`,
`bulk11_theta` (superseded second-order route of `Main.main_coeff`; not needed for `Main.main_eps2`,
replaced by `FirstOrderTerm.theta2_sharp`/`theta11_sharp`) were left sorried and have been removed.
-/

open Rqc.DiagMoments (E_det3 E_g3 E_h3 E_k3 E_offdiag E_uw det3 g3 h3 k111 k3 l3 omg)
open MeasureTheory Matrix Rqc Real

open Rqc.Spectral (psi_labM2_eq psi_labM11_eq psi_labM11_one_eq)

noncomputable section

namespace Coefficient

open OneStep (zeta3 zeta21 zeta111 zeta3_eq_integral zeta21_eq_integral zeta111_eq_integral piv_zero piv_prod_two piv_prod_three zeta3_val zeta21_val zeta111_val)

section bridges

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

theorem Psi2_eq_integral (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    Psi2 B m = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re) ^ 2
        * OneStep.piv (Setting.stepC B) (m - 1) (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h : m - 1 < k + 1 := by omega
  unfold Psi2
  simp only [h, ↓reduceDIte]
  have hne : (⟨m - 1, h⟩ : Fin (k + 1)) ≠ 0 := by
    intro h'; have := congrArg Fin.val h'; simp at this; omega
  rw [Setting.psi_stepMat, psi_labM2_eq _ _ hne]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [Real.rpow_one]
  rw [OneStep.pivots_zero_stepEig, OneStep.cj_stepEig]
  rfl

theorem Psi11_eq_integral (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    Psi11 B m = ∫ U, (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * OneStep.piv (Setting.stepC B) 1 (by omega) U
        * OneStep.piv (Setting.stepC B) (m - 1) (by omega) U ∂haarU := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h : m - 1 < k + 2 := by omega
  unfold Psi11
  simp only [h, ↓reduceDIte]
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · obtain rfl : m = 2 := by omega
    rw [show (⟨2 - 1, h⟩ : Fin (k + 2)) = 1 from rfl, Setting.psi_stepMat, psi_labM11_one_eq]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    dsimp only
    rw [OneStep.pivots_zero_stepEig, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, OneStep.cj_stepEig]
    rw [pow_two, ← mul_assoc]
    rfl
  · rw [Setting.psi_stepMat, psi_labM11_eq _ _ (by show 2 ≤ m - 1; omega)]
    refine integral_congr_ae (ae_of_all _ fun V => ?_)
    simp only [Real.rpow_one]
    rw [OneStep.pivots_zero_stepEig, OneStep.cj_stepEig]
    rfl

end bridges

/-! ## Lemma 5.1: degree-three error form -/

section deg3

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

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
(`3 ≤ m ≤ d`, note's 1-indexed `m`; l. 495–497: `E[ux_m]` from `Covariance.P3`, `E[u²x_m]` via the pivot
identity `OneStep.pivA_pivot_identity`) -/
theorem bulk2 (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33)
    (m : ℕ) (hm : 3 ≤ m) (hmd : m ≤ d) :
    |Psi2 B m - OneStep.zeta B m - Rqc.PowerSums.κ d (Setting.stepC B) * ((d : ℝ) - 3) / (d : ℝ) ^ 2|
      ≤ 2 * |g3 d (Setting.stepC B)| + |k3 d (Setting.stepC B)|
        + 3 * epsP (Setting.stepC B) * omg d (Setting.stepC B) * ((m : ℝ) - 1) := by
  have hc0 := Setting.sum_stepC B htr
  rw [Psi2_eq_integral B m (by omega) hmd, Covariance.zeta_eq_integral B m (by omega) hmd]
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
  rw [Psi11_eq_integral B m (by omega) hmd, Covariance.zeta_eq_integral B m (by omega) hmd]
  have h := bulk11_core hc0 (by omega) (by linarith) (m - 1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have hpt : ∀ U : UG (k + 3), (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
        * OneStep.piv (Setting.stepC B) 1 (by omega) U
      = (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨0, by omega⟩).re)
          * (1 + (Rqc.Cubic.Ct (Setting.stepC B) U ⟨1, by omega⟩ ⟨1, by omega⟩).re)
        - ‖Rqc.Cubic.Ct (Setting.stepC B) U ⟨0, by omega⟩ ⟨1, by omega⟩‖ ^ 2 := fun U => by
    have h2 := piv_prod_two (Setting.stepC B) U (by linarith)
    rw [piv_zero] at h2
    exact h2
  simp_rw [hpt]
  exact h

end bulk

end Coefficient
