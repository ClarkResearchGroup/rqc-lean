import ExactEntropy.Main
import ExactEntropy.Rate3.Main
import ExactEntropy.Final.EntropyBounds
import ExactEntropy.Final.DBounds
import ExactEntropy.Final.PhiGap
import RqcLean.Spectral.PowerSums

/-!
# Final forms: closed-form first-order profile, all `τ`

* `main_clean_all`: `Main.main_clean` without the hypothesis `τ ≤ d/8`.
* `main_eps2_phi`: `Main.main_eps2` with the limiting profile `φ` (closed form) in place of `φ_d`, at the cost of
  `τε/(2d²)`.
* `main_eps2_all`: `|E S_t − (log d − D(τ) + (p₃/p₂)φ(τ) + g(τ)/d²)| ≤ 16ε² + 490(1+τ)⁵/d³` for all `τ`.
For `τ > d/8` the right-hand sides exceed the trivial bound from `0 ≤ S_t ≤ log d`
(notes/derivations/all_tau/all_tau.tex).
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
    have hES0 : 0 ≤ ∫ U, Fluct.S B t U ∂(Walk.P t) := Final.integral_S_nonneg B t
    have hESlog : (∫ U, Fluct.S B t U ∂(Walk.P t)) ≤ log d := Final.integral_S_le_log B t
    have hDnn : 0 ≤ EulerMaclaurin.D τ := Final.D_nonneg τ hτ0
    have hDlog : EulerMaclaurin.D τ ≤ log (1 + τ) := Final.D_le_log τ hτ0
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

theorem main_eps2_phi (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + τ * ε / (2 * (d : ℝ) ^ 2) + Rate3.Rprime τ / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have h := main_eps2 B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  have hqsabs : |qs| ≤ ε := by
    show |Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2| ≤ Rqc.PowerSums.ε (stepC B)
    rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
    exact Rqc.PowerSums.abs_p3_le _
  have hphi : |Final.phiC τ + Rate3.Phi τ d| ≤ τ / (2 * (d : ℝ) ^ 2) := by
    rw [add_comm]; exact Final.abs_Phi_add_phiC_le d hd τ hτ0
  have hdiff :
      |(log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)
          - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)|
        ≤ τ * ε / (2 * (d : ℝ) ^ 2) := by
    have heq :
        (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)
            - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)
          = -(qs * (Final.phiC τ + Rate3.Phi τ d)) := by ring
    rw [heq, abs_neg, abs_mul]
    calc |qs| * |Final.phiC τ + Rate3.Phi τ d|
        ≤ ε * (τ / (2 * (d : ℝ) ^ 2)) :=
          mul_le_mul hqsabs hphi (abs_nonneg _) (le_trans (abs_nonneg _) hqsabs)
      _ = τ * ε / (2 * (d : ℝ) ^ 2) := by ring
  have htri := abs_sub_le (∫ U, Fluct.S B t U ∂(Walk.P t))
    (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)
    (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)
  linarith

theorem main_eps2_all (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 16 * ε ^ 2 + 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  by_cases hτd : τ ≤ (d : ℝ) / 8
  · -- τ ≤ d/8: `main_eps2_phi` plus an AM–GM absorption of the `τε` cross term, and a slack
    -- version of `Rate3.Rprime_le` absorbing `τ²/(8d)`.
    have h := main_eps2_phi B hB htr hd hε hp2 t ht hτd
    simp only at h
    have hd4 : (0 : ℝ) < (d : ℝ) ^ 4 := by positivity
    have hamgm_key : ε ^ 2 / 2 + τ ^ 2 / (8 * (d : ℝ) ^ 4) - τ * ε / (2 * (d : ℝ) ^ 2)
        = (2 * ε * (d : ℝ) ^ 2 - τ) ^ 2 / (8 * (d : ℝ) ^ 4) := by
      have hdne : (d : ℝ) ≠ 0 := hd0.ne'
      field_simp
      ring
    have hamgm : τ * ε / (2 * (d : ℝ) ^ 2) ≤ ε ^ 2 / 2 + τ ^ 2 / (8 * (d : ℝ) ^ 4) := by
      have hnn : (0 : ℝ) ≤ (2 * ε * (d : ℝ) ^ 2 - τ) ^ 2 / (8 * (d : ℝ) ^ 4) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith [hamgm_key, hnn]
    have hτ0' : 0 ≤ τ := hτ0.le
    have hR := Rate2.Rcoef_le τ hτ0'
    have hP0 : 0 ≤ Rate3.Pt τ := by unfold Rate3.Pt; positivity
    have hPle : Rate3.Pt τ ≤ 15.5 * (1 + τ) ^ 2 := by unfold Rate3.Pt; nlinarith
    have hT1 : (1 : ℝ) ≤ 1 + τ := by linarith
    have hP2le : Rate3.Pt τ ^ 2 ≤ 240.25 * (1 + τ) ^ 4 := by nlinarith [pow_le_pow_left₀ hP0 hPle 2]
    have h4le5 : (1 + τ) ^ 4 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
    -- `Rprime` with 3.088(1+τ)⁵ of slack over `Rprime_le`'s bare 490(1+τ)⁵, to absorb `τ²/(8d)`
    have hRprime_le' : Rate3.Rprime τ ≤ 486.912 * (1 + τ) ^ 5 := by
      unfold Rate3.Rprime
      nlinarith [hR, hP2le, h4le5]
    have hτd8 : 8 * τ ≤ (d : ℝ) := by linarith
    have hτ2bound : τ ^ 2 / (8 * (d : ℝ)) ≤ τ / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
      nlinarith [mul_nonneg hτ0' (sub_nonneg.mpr hτd8)]
    have hτle1τ5 : τ ≤ (1 + τ) ^ 5 := by
      have h1 : (1 + τ) ^ 1 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
      simp at h1
      linarith
    have hcleared : τ ^ 2 / (8 * (d : ℝ)) + Rate3.Rprime τ ≤ 490 * (1 + τ) ^ 5 := by
      linarith [hτ2bound, hτle1τ5, hRprime_le']
    have heq2 : τ ^ 2 / (8 * (d : ℝ) ^ 4) + Rate3.Rprime τ / (d : ℝ) ^ 3
        = (τ ^ 2 / (8 * (d : ℝ)) + Rate3.Rprime τ) / (d : ℝ) ^ 3 := by
      have hdne : (d : ℝ) ≠ 0 := hd0.ne'
      field_simp
    have hfinal2 : τ ^ 2 / (8 * (d : ℝ) ^ 4) + Rate3.Rprime τ / (d : ℝ) ^ 3
        ≤ 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
      rw [heq2]; gcongr
    linarith [h, hamgm, hfinal2, sq_nonneg ε]
  · -- τ > d/8: the trivial bound `0 ≤ ∫ S ≤ log d`, with `d < 8τ` eliminating `d` from `490(1+τ)⁵/d³`
    push Not at hτd
    have hd8τ : (d : ℝ) < 8 * τ := by linarith
    have hτge2 : (2 : ℝ) ≤ τ := by linarith
    -- pure (τ, d)-arithmetic facts first, in a small local context (nlinarith slows badly once
    -- many unrelated hypotheses about `B`/`stepC B` accumulate)
    have hτ3le : τ ^ 3 ≤ (1 + τ) ^ 3 := by
      nlinarith [pow_le_pow_left₀ hτ0.le (by linarith : τ ≤ 1 + τ) 3]
    have hτpos3 : (0 : ℝ) < τ ^ 3 := by positivity
    have hRTerm : (490 / 512 : ℝ) * (1 + τ) ^ 2 ≤ 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
      have hstepA : (490 / 512 : ℝ) * (1 + τ) ^ 2 ≤ 490 * (1 + τ) ^ 5 / (8 * τ) ^ 3 := by
        have heq1 : (490 : ℝ) * (1 + τ) ^ 5 / (8 * τ) ^ 3
            = (490 / 512) * (1 + τ) ^ 2 * ((1 + τ) ^ 3 / τ ^ 3) := by
          have hτne : τ ≠ 0 := ne_of_gt hτ0
          field_simp
          ring
        rw [heq1]
        have hratio : (1 : ℝ) ≤ (1 + τ) ^ 3 / τ ^ 3 := by
          rw [le_div_iff₀ hτpos3]; linarith [hτ3le]
        nlinarith [mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ (490 / 512) * (1 + τ) ^ 2)]
      have hd3le : (d : ℝ) ^ 3 ≤ (8 * τ) ^ 3 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ d) hd8τ.le 3
      have hstepB : 490 * (1 + τ) ^ 5 / (8 * τ) ^ 3 ≤ 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd3le
      linarith [hstepA, hstepB]
    have hlogτ1 : log (1 + τ) ≤ τ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + τ)
      linarith
    have hi : τ + 1 / 165 ≤ (490 / 512 : ℝ) * (1 + τ) ^ 2 := by
      nlinarith [sq_nonneg (τ - 2), hτge2]
    have hi' : τ + 1 / 165 ≤ 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := le_trans hi hRTerm
    have hlogd8τ : log d ≤ log (8 * τ) := Real.log_le_log hd0 hd8τ.le
    have hd2ge256 : (256 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 16), hdR]
    have hlog8τ_bound : log (8 * τ) ≤ 1.08 + τ := by
      have hlogmul : log (8 * τ) = log 8 + log τ := Real.log_mul (by norm_num) (ne_of_gt hτ0)
      have hlog8 : Real.log 8 < 2.08 := by
        have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
        have heq8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
        rw [heq8]; linarith
      have hlogτ : log τ ≤ τ - 1 := Real.log_le_sub_one_of_pos hτ0
      linarith [hlogmul, hlog8, hlogτ]
    have hpoly : τ + 1.08 + 1 / 165 ≤ (5869 / 6144 : ℝ) * (1 + τ) ^ 2 := by
      nlinarith [sq_nonneg (τ - 2), hτge2]
    -- now the entropy-side facts
    have hES0 : 0 ≤ ∫ U, Fluct.S B t U ∂(Walk.P t) := Final.integral_S_nonneg B t
    have hESlog : (∫ U, Fluct.S B t U ∂(Walk.P t)) ≤ log d := Final.integral_S_le_log B t
    have hDnn : 0 ≤ EulerMaclaurin.D τ := Final.D_nonneg τ hτ0
    have hDlog : EulerMaclaurin.D τ ≤ log (1 + τ) := Final.D_le_log τ hτ0
    have hphinn : 0 ≤ Final.phiC τ := Final.phiC_nonneg τ hτ0
    have hphile : Final.phiC τ ≤ 1 / 5 := Final.phiC_le τ hτ0
    have hgnn : 0 ≤ Rate2.g τ := Final.g_nonneg τ hτ0.le
    have hgle : Rate2.g τ ≤ 11 / 24 * (1 + τ) ^ 2 := Final.g_le τ hτ0.le
    have hqsabs : |qs| ≤ ε := by
      show |Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2| ≤ Rqc.PowerSums.ε (stepC B)
      rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
      exact Rqc.PowerSums.abs_p3_le _
    have hqsphi : |qs * Final.phiC τ| ≤ 1 / 165 := by
      rw [abs_mul, abs_of_nonneg hphinn]
      have h1 : |qs| * Final.phiC τ ≤ ε * (1 / 5) :=
        mul_le_mul hqsabs hphile hphinn (le_trans (abs_nonneg _) hqsabs)
      nlinarith [hε]
    have hgd2 : Rate2.g τ / (d : ℝ) ^ 2 ≤ Rate2.g τ / 256 :=
      div_le_div_of_nonneg_left hgnn (by norm_num) hd2ge256
    have hgd2nn : 0 ≤ Rate2.g τ / (d : ℝ) ^ 2 := div_nonneg hgnn (by positivity)
    have hgle256 : Rate2.g τ / 256 ≤ (11 / 6144 : ℝ) * (1 + τ) ^ 2 := by linarith [hgle]
    have hii1 : log (8 * τ) + 1 / 165 + Rate2.g τ / 256 ≤ (490 / 512 : ℝ) * (1 + τ) ^ 2 := by
      linarith [hlog8τ_bound, hgle256, hpoly]
    have hii : log d + 1 / 165 + Rate2.g τ / (d : ℝ) ^ 2 ≤ 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
      linarith [hlogd8τ, hgd2, hii1, hRTerm]
    obtain ⟨hXlo, hXhi⟩ := abs_le.mp hqsphi
    rw [abs_le]
    constructor
    · linarith [hES0, hDnn, hXhi, hii, sq_nonneg ε]
    · linarith [hESlog, hDlog, hXlo, hlogτ1, hi', sq_nonneg ε, hgd2nn]

end Main
