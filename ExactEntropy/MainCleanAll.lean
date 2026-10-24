import ExactEntropy.Main
import ExactEntropy.Fluct.EntropyBounds
import ExactEntropy.Analysis.DBounds
import RqcLean.Spectral.PowerSums

/-!
# `main_clean_all`: the clean first-order bound for all `τ`

`Main.main_clean_all` is `Main.main_clean` without the hypothesis `τ ≤ d/8`. For `τ > d/8` the right-hand side
exceeds the trivial bound from `0 ≤ S_t ≤ log d` (`EntropyBounds.integral_S_nonneg`, `EntropyBounds.integral_S_le_log`,
`ExactEntropy/Fluct/EntropyBounds.lean`) and `0 ≤ D(τ) ≤ log(1+τ)` (`DBounds.D_nonneg`, `DBounds.D_le_log`,
`ExactEntropy/Analysis/DBounds.lean`) (notes/derivations/all_tau/all_tau.tex). It is used by `theorem1`
(`ExactEntropy/Proof.lean`).
-/

open MeasureTheory Real Setting

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

theorem main_clean_all
    (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2)
    (t : ℕ) (ht : 1 ≤ t) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - EulerMaclaurin.D τ)|
      ≤ |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 + 3.4 * ε ^ 2 + (1 + τ) ^ 3 * log d / d := by
  intro ε τ
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  by_cases hτd : τ ≤ (d : ℝ) / 8
  · exact Main.main_clean B hB htr hd hε hp2 t ht hτd
  · push Not at hτd
    have hq0 : 0 ≤ |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 := div_nonneg (abs_nonneg _) hp2.le
    have hε2 : 0 ≤ (3.4 : ℝ) * ε ^ 2 := by positivity
    have hES0 : 0 ≤ ∫ U, Fluct.S B t U ∂(Walk.P t) := EntropyBounds.integral_S_nonneg B t
    have hESlog : (∫ U, Fluct.S B t U ∂(Walk.P t)) ≤ log d := EntropyBounds.integral_S_le_log B t
    have hDnn : 0 ≤ EulerMaclaurin.D τ := DBounds.D_nonneg τ hτ0
    have hDlog : EulerMaclaurin.D τ ≤ log (1 + τ) := DBounds.D_le_log τ hτ0
    -- `mainFinal_`-prefixed local facts: (1+τ)³ ≥ d for τ ≥ d/8, d ≥ 16 (an elementary cubic bound)
    have mainFinal_hcubic : ((8 : ℝ) + d) ^ 3 ≥ 512 * d := by
      nlinarith [sq_nonneg ((d : ℝ) - 16), mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) - 16)
        (by nlinarith [sq_nonneg (d : ℝ)] : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 40 * (d : ℝ) + 320)]
    have mainFinal_h18 : (1 + (d : ℝ) / 8) ^ 3 ≥ d := by nlinarith [mainFinal_hcubic]
    have hlem3 : (d : ℝ) ≤ (1 + τ) ^ 3 := by
      have hτge : 1 + (d : ℝ) / 8 ≤ 1 + τ := by linarith
      have hnn : (0 : ℝ) ≤ 1 + (d : ℝ) / 8 := by linarith
      calc (d : ℝ) ≤ (1 + (d : ℝ) / 8) ^ 3 := mainFinal_h18
        _ ≤ (1 + τ) ^ 3 := pow_le_pow_left₀ hnn hτge 3
    have hlogd0 : 0 ≤ log d := Real.log_nonneg (by linarith)
    have hlogd_le : log d ≤ (1 + τ) ^ 3 * log d / d := by
      rw [le_div_iff₀ hd0]
      nlinarith [hlem3, hlogd0]
    have hlogdgt1 : (1 : ℝ) < log d := by
      have hlog16 : (1 : ℝ) < Real.log 16 := by
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have hlog16eq : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
        rw [hlog16eq]; linarith
      calc (1 : ℝ) < Real.log 16 := hlog16
        _ ≤ log d := Real.log_le_log (by norm_num) hdR
    have hDle : EulerMaclaurin.D τ ≤ (1 + τ) ^ 3 * log d / d := by
      by_cases hcase : EulerMaclaurin.D τ ≤ log d
      · linarith [hlogd_le]
      · push Not at hcase
        have h1τd : (d : ℝ) < 1 + τ := by
          by_contra hcon
          push Not at hcon
          have hle : log (1 + τ) ≤ log d := Real.log_le_log (by linarith) hcon
          linarith [hDlog]
        have hlogdpos : 0 < log d := by linarith
        have ha : (0 : ℝ) < (1 + τ) ^ 3 * log d := mul_pos (by positivity) hlogdpos
        have hstep1 : (1 + τ) ^ 3 * log d / (1 + τ) < (1 + τ) ^ 3 * log d / d :=
          div_lt_div_of_pos_left ha hd0 h1τd
        have hsimp : (1 + τ) ^ 3 * log d / (1 + τ) = (1 + τ) ^ 2 * log d := by
          have hτne : (1 + τ) ≠ 0 := by positivity
          field_simp
        have hlogτ1 : log (1 + τ) ≤ τ := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + τ)
          linarith
        have hchain : (1 + τ) ≤ (1 + τ) ^ 2 := by nlinarith
        have hchain2 : (1 + τ) ^ 2 ≤ (1 + τ) ^ 2 * log d := by nlinarith [hlogdgt1]
        rw [hsimp] at hstep1
        linarith [hDlog]
    rw [abs_le]
    constructor
    · linarith [hDnn, hlogd_le, hq0, hε2, hES0]
    · linarith [hDle, hq0, hε2, hESlog]

end Main
