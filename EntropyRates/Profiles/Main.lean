import ExactEntropy.Main
import EntropyRates.FirstOrderTerm.Main
import ExactEntropy.Fluct.EntropyBounds
import ExactEntropy.Analysis.DBounds
import EntropyRates.Profiles.PhiGap
import RqcLean.Spectral.PowerSums

/-!
# Final forms: closed-form first-order profile, all `τ`

* `main_eps2_phi`: `Main.main_eps2` with the limiting profile `φ` (closed form) in place of `φ_d`, at the cost of
  `τε/(2d²)`.
* `main_eps2_all`: `|E S_t − (log d − D(τ) + (p₃/p₂)φ(τ) + g(τ)/d²)| ≤ 16ε² + 490(1+τ)⁵/d³` for all `τ`.
For `τ > d/8` the right-hand sides exceed the trivial bound from `0 ≤ S_t ≤ log d`
(notes/derivations/all_tau/all_tau.tex). The same extension of `Main.main_clean` to all `τ`, `Main.main_clean_all`,
is in `ExactEntropy/MainCleanAll.lean`.
-/

open MeasureTheory Real Setting

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

theorem main_eps2_phi (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + τ * ε / (2 * (d : ℝ) ^ 2) + FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have h := main_eps2 B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  have hqsabs : |qs| ≤ ε := by
    show |Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2| ≤ Rqc.PowerSums.ε (stepC B)
    rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
    exact Rqc.PowerSums.abs_p3_le _
  have hphi : |Profiles.phiC τ + FirstOrderTerm.Phi τ d| ≤ τ / (2 * (d : ℝ) ^ 2) := by
    rw [add_comm]; exact Profiles.abs_Phi_add_phiC_le d hd τ hτ0
  have hdiff :
      |(log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)
          - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)|
        ≤ τ * ε / (2 * (d : ℝ) ^ 2) := by
    have heq :
        (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)
            - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)
          = -(qs * (Profiles.phiC τ + FirstOrderTerm.Phi τ d)) := by ring
    rw [heq, abs_neg, abs_mul]
    calc |qs| * |Profiles.phiC τ + FirstOrderTerm.Phi τ d|
        ≤ ε * (τ / (2 * (d : ℝ) ^ 2)) :=
          mul_le_mul hqsabs hphi (abs_nonneg _) (le_trans (abs_nonneg _) hqsabs)
      _ = τ * ε / (2 * (d : ℝ) ^ 2) := by ring
  have htri := abs_sub_le (∫ U, Fluct.S B t U ∂(Walk.P t))
    (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)
    (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)
  linarith

theorem main_eps2_all (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 16 * ε ^ 2 + 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  by_cases hτd : τ ≤ (d : ℝ) / 8
  · -- τ ≤ d/8: `main_eps2_phi` plus an AM–GM absorption of the `τε` cross term, and a slack
    -- version of `FirstOrderTerm.Rprime_le` absorbing `τ²/(8d)`.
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
    have hR := Coefficient.Rcoef_le τ hτ0'
    have hP0 : 0 ≤ FirstOrderTerm.Pt τ := by unfold FirstOrderTerm.Pt; positivity
    have hPle : FirstOrderTerm.Pt τ ≤ 15.5 * (1 + τ) ^ 2 := by unfold FirstOrderTerm.Pt; nlinarith
    have hT1 : (1 : ℝ) ≤ 1 + τ := by linarith
    have hP2le : FirstOrderTerm.Pt τ ^ 2 ≤ 240.25 * (1 + τ) ^ 4 := by nlinarith [pow_le_pow_left₀ hP0 hPle 2]
    have h4le5 : (1 + τ) ^ 4 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
    -- `Rprime` with 3.088(1+τ)⁵ of slack over `Rprime_le`'s bare 490(1+τ)⁵, to absorb `τ²/(8d)`
    have hRprime_le' : FirstOrderTerm.Rprime τ ≤ 486.912 * (1 + τ) ^ 5 := by
      unfold FirstOrderTerm.Rprime
      nlinarith [hR, hP2le, h4le5]
    have hτd8 : 8 * τ ≤ (d : ℝ) := by linarith
    have hτ2bound : τ ^ 2 / (8 * (d : ℝ)) ≤ τ / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
      nlinarith [mul_nonneg hτ0' (sub_nonneg.mpr hτd8)]
    have hτle1τ5 : τ ≤ (1 + τ) ^ 5 := by
      have h1 : (1 + τ) ^ 1 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
      simp at h1
      linarith
    have hcleared : τ ^ 2 / (8 * (d : ℝ)) + FirstOrderTerm.Rprime τ ≤ 490 * (1 + τ) ^ 5 := by
      linarith [hτ2bound, hτle1τ5, hRprime_le']
    have heq2 : τ ^ 2 / (8 * (d : ℝ) ^ 4) + FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3
        = (τ ^ 2 / (8 * (d : ℝ)) + FirstOrderTerm.Rprime τ) / (d : ℝ) ^ 3 := by
      have hdne : (d : ℝ) ≠ 0 := hd0.ne'
      field_simp
    have hfinal2 : τ ^ 2 / (8 * (d : ℝ) ^ 4) + FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3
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
    have hES0 : 0 ≤ ∫ U, Fluct.S B t U ∂(Walk.P t) := EntropyBounds.integral_S_nonneg B t
    have hESlog : (∫ U, Fluct.S B t U ∂(Walk.P t)) ≤ log d := EntropyBounds.integral_S_le_log B t
    have hDnn : 0 ≤ EulerMaclaurin.D τ := DBounds.D_nonneg τ hτ0
    have hDlog : EulerMaclaurin.D τ ≤ log (1 + τ) := DBounds.D_le_log τ hτ0
    have hphinn : 0 ≤ Profiles.phiC τ := Profiles.phiC_nonneg τ hτ0
    have hphile : Profiles.phiC τ ≤ 1 / 5 := Profiles.phiC_le τ hτ0
    have hgnn : 0 ≤ Coefficient.g τ := Profiles.g_nonneg τ hτ0.le
    have hgle : Coefficient.g τ ≤ 11 / 24 * (1 + τ) ^ 2 := Profiles.g_le τ hτ0.le
    have hqsabs : |qs| ≤ ε := by
      show |Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2| ≤ Rqc.PowerSums.ε (stepC B)
      rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
      exact Rqc.PowerSums.abs_p3_le _
    have hqsphi : |qs * Profiles.phiC τ| ≤ 1 / 165 := by
      rw [abs_mul, abs_of_nonneg hphinn]
      have h1 : |qs| * Profiles.phiC τ ≤ ε * (1 / 5) :=
        mul_le_mul hqsabs hphile hphinn (le_trans (abs_nonneg _) hqsabs)
      nlinarith [hε]
    have hgd2 : Coefficient.g τ / (d : ℝ) ^ 2 ≤ Coefficient.g τ / 256 :=
      div_le_div_of_nonneg_left hgnn (by norm_num) hd2ge256
    have hgd2nn : 0 ≤ Coefficient.g τ / (d : ℝ) ^ 2 := div_nonneg hgnn (by positivity)
    have hgle256 : Coefficient.g τ / 256 ≤ (11 / 6144 : ℝ) * (1 + τ) ^ 2 := by linarith [hgle]
    have hii1 : log (8 * τ) + 1 / 165 + Coefficient.g τ / 256 ≤ (490 / 512 : ℝ) * (1 + τ) ^ 2 := by
      linarith [hlog8τ_bound, hgle256, hpoly]
    have hii : log d + 1 / 165 + Coefficient.g τ / (d : ℝ) ^ 2 ≤ 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
      linarith [hlogd8τ, hgd2, hii1, hRTerm]
    obtain ⟨hXlo, hXhi⟩ := abs_le.mp hqsphi
    rw [abs_le]
    constructor
    · linarith [hES0, hDnn, hXhi, hii, sq_nonneg ε]
    · linarith [hESlog, hDlog, hXlo, hlogτ1, hi', sq_nonneg ε, hgd2nn]

end Main
