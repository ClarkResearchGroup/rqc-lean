import EntropyRates.FirstOrderTerm.Mean
import EntropyRates.FirstOrderTerm.Comparisons
import EntropyRates.Coefficient.Glue
import EntropyRates.AllTau.Concentration
import EntropyRates.AllTau.Absorb
import EntropyRates.AllTau.Envelope
import EntropyRates.Profiles.PhiGap
import ExactEntropy.Fluct.EntropyBounds
import ExactEntropy.Analysis.DBounds
import ExactEntropy.EulerMaclaurinJ
import RqcLean.Spectral.PowerSums

/-!
# The mean entropy to second order, for all `τ`

* **`Main.main_eps4_q`** (the form before AM–GM): `|E S_t − (log d − D − q_sΦ + g/d²)| ≤ 9ε²
  + q·τ/d²·(2.93 + 2.36 log d + 0.51τ) + R₄(τ)/d³ + K̃(τ)/d⁴`, `q = |p₃|/p₂`. By `AllTau.entropy_split`, `E S` is
  `log d − E D̂ + Cov(D̂,Z) − (1/2 + D(τ)) Var Z` up to the concentration of `S`; the three terms are
  `FirstOrderTerm.mean3` with `EulerMaclaurin.EDbound_tilde`, `FirstOrderTerm.cov3` with `Coefficient.covB_bound`, and
  `Coefficient.varZ_VB` with `Coefficient.VB_bound`. `2.72 + 2.265 + 4 + 0.012 = 8.997`.
* **`Main.main_eps4`** (Theorem 1): `… ≤ 9.5ε² + R₄/d³ + (P²(1+log d)²/2 + K̃)/d⁴` (`AllTau.absorb4`, `c = 0`).
* **`Main.main_eps4_phi`** (Corollary 1.2): closed-form `φ`, `… ≤ 9.5ε² + R₄/d³ + ((P(1+log d) + τ/2)²/2 + K̃)/d⁴`
  (`Profiles.abs_Phi_add_phiC_le`, then `AllTau.absorb4` with `c = τ/2`: no extra `ε²`).
* `Main.main_eps4_envelope`: Theorem 1 with `150(1+τ)³log(2+τ)/d³` (`AllTau.R4_le`).
* **`Main.main_eps4_all`** (Prop. 7.1, Lean form): all `τ`, `φ` form,
  `… ≤ 9.5ε² + 1300(1+τ)³log(2+τ)/d³ + 9(1+τ)⁴(1+log d)²/d⁴`.
-/

open MeasureTheory Real Setting

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- Theorem 1 before the AM–GM step: the error linear in `q = |p₃|/p₂` is the one of the covariance `Cov(D̂,Z)` -/
theorem main_eps4_q (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 9 * ε ^ 2
        + |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2
          * (τ / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ))
        + AllTau.R4 τ / (d : ℝ) ^ 3 + EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have hκ := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hτ : 0 < τ := mul_pos hκ (by exact_mod_cast ht)
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith only [hdR]
  set q := Coefficient.qq (stepC B) with hqdef
  -- the parts
  have hsplit := AllTau.entropy_split B hB htr hd hε hp2 t ht hτd
  have hmean := FirstOrderTerm.mean3 B hB htr hd hε hp2 t ht hτd
  have hcov := FirstOrderTerm.cov3 B hB htr hd hε hp2 t ht hτd
  have hvar := Coefficient.varZ_VB B hB htr hd hε hp2 t ht hτd
  have hVB := Coefficient.VB_bound d hd τ hτ hτd
  have hcovB := Coefficient.covB_bound d hd τ hτ hτd
  have hEM := EulerMaclaurin.EDbound_tilde τ hτ d (by omega)
  have hg := Coefficient.g_eq τ
  have hf := Coefficient.ffun_eq τ hτ.ne'
  have hD0 := DBounds.D_nonneg τ hτ
  have hDl := DBounds.D_le_log τ hτ
  have hlτ : log (1 + τ) ≤ τ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + τ by linarith only [hτ]); linarith only [this]
  have hqs : FirstOrderTerm.qs (stepC B) = qs := rfl
  rw [hqs] at hmean
  unfold FirstOrderTerm.dCov at hcov
  simp only at hsplit
  have hqdef' : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 = q := rfl
  rw [hqdef']
  -- names
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t)
  set ED := ∫ U, Walk.Dhat B t U ∂(Walk.P t)
  set V := ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t
  set CZ := Covariance.covDZ B t
  set VB := Coefficient.VBf d (τ / d)
  set EM := EulerMaclaurin.EDEM τ d
  set CB := Covariance.covB d τ
  set Dτ := EulerMaclaurin.D τ
  set δ := EulerMaclaurin.δD τ
  set cf := Coefficient.cfun τ
  set Φ := FirstOrderTerm.Phi τ d
  set l := log (1 + τ)
  -- the two errors of the variance, multiplied by `1/2 + D(τ)`
  have hw0 : 0 ≤ 1 / 2 + Dτ := by linarith only [hD0]
  have hT3 : 0 ≤ (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by positivity
  have b1 : |(1 / 2 + Dτ) * (V - VB)| ≤ 0.012 * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg hw0]
    have h1 := mul_le_mul_of_nonneg_left hvar hw0
    refine h1.trans ?_
    have hx : τ / (d : ℝ) ≤ 1 / 8 := by rw [div_le_iff₀ hd0]; linarith only [hτd]
    have hy : (1 / 2 + Dτ) / (d : ℝ) ≤ 5 / 32 := by
      rw [div_le_iff₀ hd0]; linarith only [hDl, hlτ, hτd, hdR]
    have h2 := mul_le_mul hy hx (div_nonneg hτ.le hd0.le) (by norm_num)
    have e : (1 / 2 + Dτ) * (0.6 * ε ^ 2 * τ / (d : ℝ) ^ 2)
        = 0.6 * ε ^ 2 * ((1 / 2 + Dτ) / (d : ℝ) * (τ / (d : ℝ))) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 0.6 * ε ^ 2 by positivity)
    have e' : (1 / 2 + Dτ) * (0.6 * Rqc.PowerSums.ε (stepC B) ^ 2 * (Rqc.PowerSums.κ d (stepC B) * t) / (d : ℝ) ^ 2)
        = (1 / 2 + Dτ) * (0.6 * ε ^ 2 * τ / (d : ℝ) ^ 2) := rfl
    rw [e', e]
    nlinarith only [h3, sq_nonneg ε]
  have b2 : |(1 / 2 + Dτ) * (VB - τ ^ 2 / (2 * (d : ℝ) ^ 2))|
      ≤ (0.084 + 0.168 * l) * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by
    rw [abs_mul, abs_of_nonneg hw0]
    have h1 := mul_le_mul_of_nonneg_left hVB hw0
    have h2 := mul_le_mul_of_nonneg_right hDl hT3
    have e : (1 / 2 + Dτ) * (0.168 * (1 + τ) ^ 3 / (d : ℝ) ^ 3)
        = 0.084 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) + 0.168 * (Dτ * ((1 + τ) ^ 3 / (d : ℝ) ^ 3)) := by ring
    linarith only [h1, h2, e]
  have b3 : ((0.168 * Coefficient.ellT τ + 1.314) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
      ≤ (2.005 + 0.168 * l) * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by
    have h3 : τ ^ 3 / (d : ℝ) ^ 3 ≤ (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by gcongr; linarith only []
    have e : ((0.168 * Coefficient.ellT τ + 1.314) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
        = (1.504512 + 0.168 * l) * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) + τ ^ 3 / (d : ℝ) ^ 3 / 2 := by
      unfold Coefficient.ellT; ring
    rw [e]
    nlinarith only [h3, hT3]
  have hR : AllTau.R4 τ / (d : ℝ) ^ 3
      = (3.3 + 0.34 * l) * ((1 + τ) ^ 3 / (d : ℝ) ^ 3)
        + AllTau.yT τ * (1.66 * τ + 17.7 * √(τ * (1 + τ))) / (d : ℝ) ^ 3 := by
    unfold AllTau.R4; ring
  have hl0 : 0 ≤ l * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) :=
    mul_nonneg (Real.log_nonneg (by linarith only [hτ])) hT3
  have hcov' : |CZ - CB| ≤ q * (τ / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ)) + 2.265 * ε ^ 2 := by
    refine hcov.trans (le_of_eq ?_)
    ring
  have e12 : 1.2 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 = 1.2 * ((1 + τ) ^ 3 / (d : ℝ) ^ 3) := by ring
  rw [e12] at hsplit
  have key : ES - (log d - Dτ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2)
      = (ES - (log d - ED + CZ - (1 / 2 + Dτ) * V)) - (ED - EM - qs * Φ)
        - (EM - Dτ - δ / (d : ℝ) ^ 2) + (CZ - CB) + (CB - cf / (d : ℝ) ^ 2)
        - (1 / 2 + Dτ) * (V - VB) - (1 / 2 + Dτ) * (VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) := by
    rw [hg, hf]; field_simp; ring
  have tri : ∀ a b c e f g h : ℝ,
      |a - b - c + e + f - g - h| ≤ |a| + |b| + |c| + |e| + |f| + |g| + |h| := by
    intro a b c e f g h
    have h1 := abs_sub (a - b - c + e + f - g) h
    have h2 := abs_sub (a - b - c + e + f) g
    have h3 := abs_add_le (a - b - c + e) f
    have h4 := abs_add_le (a - b - c) e
    have h5 := abs_sub (a - b) c
    have h6 := abs_sub a b
    linarith only [h1, h2, h3, h4, h5, h6]
  rw [key, hR]
  refine (tri _ _ _ _ _ _ _).trans ?_
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  linarith only [hsplit, hmean, hEM, hcov', hcovB, b1, b2, b3, hT3, hl0, he2]

/-- **Theorem 1** of rate_note4 -/
theorem main_eps4 (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 9.5 * ε ^ 2 + AllTau.R4 τ / (d : ℝ) ^ 3
        + (FirstOrderTerm.Pt τ ^ 2 * (1 + log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have h := main_eps4_q B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hqε : Coefficient.qq (stepC B) ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hab := AllTau.absorb4 d (Coefficient.qq (stepC B)) ε τ 0 hdR hqε hτ0 le_rfl
  have hqdef' : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 = Coefficient.qq (stepC B) := rfl
  rw [hqdef'] at h
  have hsplit : (FirstOrderTerm.Pt τ ^ 2 * (1 + log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4
      = (FirstOrderTerm.Pt τ * (1 + log d) + 0) ^ 2 / (2 * (d : ℝ) ^ 4) + EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 := by
    field_simp; ring
  have hz : Coefficient.qq (stepC B) * (τ / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ) + 0 / (d : ℝ) ^ 2)
      = Coefficient.qq (stepC B) * (τ / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ)) := by ring
  rw [hz] at hab
  rw [hsplit]
  linarith

/-- **Corollary 1.2** of rate_note4: the closed-form profile `φ` -/
theorem main_eps4_phi (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 9.5 * ε ^ 2 + AllTau.R4 τ / (d : ℝ) ^ 3
        + ((FirstOrderTerm.Pt τ * (1 + log d) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have h := main_eps4_q B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  set q := Coefficient.qq (stepC B) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hqε : q ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hqdef' : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 = q := rfl
  rw [hqdef'] at h
  have hqsabs : |qs| = q := by
    show |Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2| = q
    rw [abs_div, abs_of_pos hp2]
    rfl
  have hphi : |Profiles.phiC τ + FirstOrderTerm.Phi τ d| ≤ τ / (2 * (d : ℝ) ^ 2) := by
    rw [add_comm]; exact Profiles.abs_Phi_add_phiC_le d hd τ hτ0
  have hdiff :
      |(log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)
          - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)|
        ≤ q * ((τ / 2) / (d : ℝ) ^ 2) := by
    have heq :
        (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)
            - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)
          = -(qs * (Profiles.phiC τ + FirstOrderTerm.Phi τ d)) := by ring
    rw [heq, abs_neg, abs_mul, hqsabs]
    have : τ / (2 * (d : ℝ) ^ 2) = (τ / 2) / (d : ℝ) ^ 2 := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hphi hq0
  have htri := abs_sub_le (∫ U, Fluct.S B t U ∂(Walk.P t))
    (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)
    (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)
  have hab := AllTau.absorb4 d q ε τ (τ / 2) hdR hqε hτ0.le (by linarith)
  have hsplit : ((FirstOrderTerm.Pt τ * (1 + log d) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4
      = (FirstOrderTerm.Pt τ * (1 + log d) + τ / 2) ^ 2 / (2 * (d : ℝ) ^ 4)
        + EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 := by
    field_simp
  have hmul : q * (τ / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ) + τ / 2 / (d : ℝ) ^ 2)
      = q * (τ / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ))
        + q * ((τ / 2) / (d : ℝ) ^ 2) := by ring
  rw [hmul] at hab
  rw [hsplit]
  linarith

/-- Theorem 1 of rate_note4 with the envelope `R₄ ≤ 150(1+τ)³log(2+τ)` -/
theorem main_eps4_envelope (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 9.5 * ε ^ 2 + 150 * (1 + τ) ^ 3 * log (2 + τ) / (d : ℝ) ^ 3
        + (FirstOrderTerm.Pt τ ^ 2 * (1 + log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have h := main_eps4 B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hR := AllTau.R4_le τ hτ0
  have := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)
  linarith

/-- **Proposition 7.1** of rate_note4 (Lean form): all `τ`, closed-form `φ` -/
theorem main_eps4_all (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Profiles.phiC τ + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 9.5 * ε ^ 2 + 1300 * (1 + τ) ^ 3 * log (2 + τ) / (d : ℝ) ^ 3
        + 9 * (1 + τ) ^ 4 * (1 + log d) ^ 2 / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  have hlogd0 : 0 ≤ log (d : ℝ) := Real.log_nonneg (by linarith)
  have hH0 : 0 ≤ (1 + τ) ^ 3 * log (2 + τ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hd4term : 0 ≤ 9 * (1 + τ) ^ 4 * (1 + log d) ^ 2 / (d : ℝ) ^ 4 := by positivity
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  by_cases hτd : τ ≤ (d : ℝ) / 8
  · have h := main_eps4_phi B hB htr hd hε hp2 t ht hτd
    simp only at h
    have hR := AllTau.R4_le τ hτ0.le
    have hR' : AllTau.R4 τ / (d : ℝ) ^ 3 ≤ 1300 * (1 + τ) ^ 3 * log (2 + τ) / (d : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hc := AllTau.d4_coeff_le τ (log d) hτ0.le hlogd0
    have hc' : ((FirstOrderTerm.Pt τ * (1 + log d) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4
        ≤ 9 * (1 + τ) ^ 4 * (1 + log d) ^ 2 / (d : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right hc (by positivity)
    linarith
  · rw [not_le] at hτd
    have hd8τ : (d : ℝ) < 8 * τ := by linarith
    have hsc := AllTau.alltau_scalar d τ hdR hd8τ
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
      nlinarith [hε]
    have hgd : Coefficient.g τ / (d : ℝ) ^ 2 ≤ 11 / 24 * (1 + τ) ^ 2 / (d : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hgle (by positivity)
    have hgd0 : 0 ≤ Coefficient.g τ / (d : ℝ) ^ 2 := div_nonneg hgnn (by positivity)
    have hlogd8 : log d ≤ log (8 * τ) := Real.log_le_log hd0 hd8τ.le
    have hlog1τ : log (1 + τ) ≤ log (8 * τ) := Real.log_le_log (by linarith) (by linarith)
    obtain ⟨hXlo, hXhi⟩ := abs_le.mp hqsphi
    rw [abs_le]
    constructor
    · linarith
    · linarith

end Main
