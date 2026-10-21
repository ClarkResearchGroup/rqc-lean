import ExactEntropy.Final.Main
import ExactEntropy.Rate4.Cubic
import ExactEntropy.Rate4.Absorb
import ExactEntropy.Rate4.Envelope
import RqcLean.Spectral.PowerSums

/-!
# Rate note 4, §5 and §7: Theorem 1, Corollaries 1.1–1.2, Proposition 7.1 (Lean forms)

* **`Main.main_eps4_q`** (Remark 7.3(1), the form before AM–GM): `|E S_t − (log d − D − q_sΦ + g/d²)| ≤ 14.9ε²
  + q·τ/d²·(15.01 + 15.48 log d + 0.51τ) + R₄(τ)/d³ + K̃(τ)/d⁴`, `q = |p₃|/p₂`. Glue, as `Main.main_eps2`, with
  `Rate4.cubic_bound` for `Rate2.mom_bound` (9-term triangle inequality, the cubic remainder is one term),
  `EulerMaclaurin.EDbound_tilde` for `Rate2.EDEM_bound`, and no `Rate3.absorb`. `14.8913 ≤ 14.9`.
* **`Main.main_eps4`** (Theorem 1): `… ≤ 15.4ε² + R₄/d³ + (P²(1+log d)²/2 + K̃)/d⁴` (`Rate4.absorb4`, `c = 0`).
* **`Main.main_eps4_phi`** (Corollary 1.2): closed-form `φ`, `… ≤ 15.4ε² + R₄/d³ + ((P(1+log d) + τ/2)²/2 + K̃)/d⁴`
  (`Final.abs_Phi_add_phiC_le`, then `Rate4.absorb4` with `c = τ/2`: no extra `ε²`).
* `Main.main_eps4_envelope`: Theorem 1 with `150(1+τ)³log(2+τ)/d³` (`Rate4.R4_le`).
* **`Main.main_eps4_all`** (Prop. 7.1, Lean form): all `τ`, `φ` form,
  `… ≤ 15.4ε² + 1300(1+τ)³log(2+τ)/d³ + 9(1+τ)⁴(1+log d)²/d⁴`.
-/

open MeasureTheory Real Setting

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- rate_note4, Theorem 1 before the AM–GM step (Remark 7.3(1)) -/
theorem main_eps4_q (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 14.9 * ε ^ 2
        + |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2
          * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ))
        + Rate4.R4 τ / (d : ℝ) ^ 3 + EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hκ := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hτ : 0 < τ := mul_pos hκ (by exact_mod_cast ht)
  set q := Rate2.qq (stepC B) with hqdef
  -- the parts
  have hdec := Rate2.decomp2 B (by omega) hB t
  have hmom := Rate4.cubic_bound B hB htr hd hε hp2 t ht hτd
  have hreg := Rate3.regroup_T B t
  have hmean := Rate3.mean3 B hB htr hd hε hp2 t ht hτd
  have hcov := Rate3.cov3 B hB htr hd hε hp2 t ht hτd
  have hdz := Rate3.dz23 B hB htr hd hε hp2 t ht hτd
  have hcal := Rate2.calTB_eq d τ
  have hvar := Rate2.varZ_VB B hB htr hd hε hp2 t ht hτd
  have hVB := Rate2.VB_bound d hd τ hτ hτd
  have hcovB := Rate2.covB_bound d hd τ hτ hτd
  have hdzB := Rate2.dz2B_bound d hd τ hτ hτd
  have hEM := EulerMaclaurin.EDbound_tilde τ hτ d (by omega)
  have hg := Rate2.g_eq τ
  have hf := Rate2.ffun_eq τ hτ.ne'
  have hqs : Rate3.qs (stepC B) = qs := rfl
  rw [hqs] at hmean
  -- names
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t)
  set L := ∫ U, Real.log (Walk.Z B t U) ∂Walk.P t
  set V := ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t
  set Gc := ∫ U, Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 ∂Walk.P t
  set VB := Rate2.VBf d (τ / d)
  set EM := EulerMaclaurin.EDEM τ d
  set CB := Rate.covB d τ
  set DZ := Rate2.dz2B d τ
  set Dτ := EulerMaclaurin.D τ
  set δ := EulerMaclaurin.δD τ
  set cf := Rate2.cfun τ
  set a0 := Rate3.dT0 B t
  set a1 := Rate3.dZ2 B t
  set a2 := Rate3.dCov B t
  set Φ := Rate3.Phi τ d
  have ha0 : a0 = ∫ U, Walk.Dhat B t U ∂(Walk.P t) - EM := rfl
  -- the identity (eq. (err))
  have key : ES - (log d - Dτ - qs * Φ + Rate2.g τ / (d : ℝ) ^ 2)
      = -((V - VB) / 2) - (VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) / 2 - (a0 - qs * Φ) - a1 + a2
        - (EM - Dτ - δ / (d : ℝ) ^ 2) + (CB - cf / (d : ℝ) ^ 2)
        - (DZ - τ ^ 2 * Dτ / (2 * (d : ℝ) ^ 2)) + (L + V / 2 + Gc) := by
    rw [hg, hf]
    have hES : ES = log d + (L - (a0 + a1 - a2 + (EM - CB + DZ)) + Gc) := by
      rw [← hcal, ← hreg]; linarith
    rw [hES]
    field_simp
    ring
  rw [key]
  have hmean' : |a0 - qs * Φ| ≤ 2.72 * ε ^ 2 := by rw [ha0]; exact hmean
  have b1 : |(V - VB) / 2| ≤ 0.0023 * ε ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have b2 : |(VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) / 2| ≤ 0.084 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc |VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)| ≤ 0.168 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 := hVB
      _ = 0.084 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 * 2 := by ring
  have hmom' : |L + V / 2 + Gc| ≤ Rate4.Rc τ / (d : ℝ) ^ 3 := hmom
  have tri : ∀ a b c e f g h i j : ℝ,
      |-a - b - c - e + f - g + h - i + j|
        ≤ |a| + |b| + |c| + |e| + |f| + |g| + |h| + |i| + |j| := by
    intro a b c e f g h i j
    have := abs_add_le (-a - b - c - e + f - g + h - i) j
    have := abs_sub (-a - b - c - e + f - g + h) i
    have := abs_add_le (-a - b - c - e + f - g) h
    have := abs_sub (-a - b - c - e + f) g
    have := abs_add_le (-a - b - c - e) f
    have := abs_sub (-a - b - c) e
    have := abs_sub (-a - b) c
    have := abs_sub (-a) b
    have := abs_neg a
    linarith
  have h9 := tri ((V - VB) / 2) ((VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) / 2) (a0 - qs * Φ) a1 a2
    (EM - Dτ - δ / (d : ℝ) ^ 2) (CB - cf / (d : ℝ) ^ 2) (DZ - τ ^ 2 * Dτ / (2 * (d : ℝ) ^ 2))
    (L + V / 2 + Gc)
  have hR : Rate4.R4 τ / (d : ℝ) ^ 3
      = 0.084 * (1 + τ) ^ 3 / (d : ℝ) ^ 3
        + ((0.168 * Rate2.ellT τ + 1.314) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
        + ((0.467 * Rate2.ellT τ + 2.526) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
        + Rate4.Rc τ / (d : ℝ) ^ 3 := by
    unfold Rate4.R4; field_simp; ring
  have hqq : q * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ))
      = τ * q / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ)
        + τ * q / (d : ℝ) ^ 2 * (12.08 + 13.12 * Real.log d) := by ring
  have hqdef' : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 = q := rfl
  rw [hqdef']
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  have hcov' : |a2| ≤ τ * q / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ) + 2.222 * ε ^ 2 := hcov
  have hdz' : |a1| ≤ τ * q / (d : ℝ) ^ 2 * (12.08 + 13.12 * Real.log d) + 9.947 * ε ^ 2 := hdz
  linarith

/-- **Theorem 1** of rate_note4 -/
theorem main_eps4 (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + Rate4.R4 τ / (d : ℝ) ^ 3
        + (Rate3.Pt τ ^ 2 * (1 + log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have h := main_eps4_q B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hq0 : 0 ≤ Rate2.qq (stepC B) := div_nonneg (abs_nonneg _) hp2.le
  have hqε : Rate2.qq (stepC B) ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hab := Rate4.absorb4 d (Rate2.qq (stepC B)) ε τ 0 hdR hq0 hqε hτ0 le_rfl
  have hqdef' : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 = Rate2.qq (stepC B) := rfl
  rw [hqdef'] at h
  have hsplit : (Rate3.Pt τ ^ 2 * (1 + log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4
      = (Rate3.Pt τ * (1 + log d) + 0) ^ 2 / (2 * (d : ℝ) ^ 4) + EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 := by
    field_simp; ring
  have hz : Rate2.qq (stepC B) * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ) + 0 / (d : ℝ) ^ 2)
      = Rate2.qq (stepC B) * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ)) := by ring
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
        - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + Rate4.R4 τ / (d : ℝ) ^ 3
        + ((Rate3.Pt τ * (1 + log d) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have h := main_eps4_q B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hτ0 : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  set q := Rate2.qq (stepC B) with hqdef
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hp2.le
  have hqε : q ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  have hqdef' : |Rqc.PowerSums.p (stepC B) 3| / Rqc.PowerSums.p (stepC B) 2 = q := rfl
  rw [hqdef'] at h
  have hqsabs : |qs| = q := by
    show |Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2| = q
    rw [abs_div, abs_of_pos hp2]
    rfl
  have hphi : |Final.phiC τ + Rate3.Phi τ d| ≤ τ / (2 * (d : ℝ) ^ 2) := by
    rw [add_comm]; exact Final.abs_Phi_add_phiC_le d hd τ hτ0
  have hdiff :
      |(log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)
          - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)|
        ≤ q * ((τ / 2) / (d : ℝ) ^ 2) := by
    have heq :
        (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)
            - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)
          = -(qs * (Final.phiC τ + Rate3.Phi τ d)) := by ring
    rw [heq, abs_neg, abs_mul, hqsabs]
    have : τ / (2 * (d : ℝ) ^ 2) = (τ / 2) / (d : ℝ) ^ 2 := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hphi hq0
  have htri := abs_sub_le (∫ U, Fluct.S B t U ∂(Walk.P t))
    (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)
    (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)
  have hab := Rate4.absorb4 d q ε τ (τ / 2) hdR hq0 hqε hτ0.le (by linarith)
  have hsplit : ((Rate3.Pt τ * (1 + log d) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4
      = (Rate3.Pt τ * (1 + log d) + τ / 2) ^ 2 / (2 * (d : ℝ) ^ 4)
        + EulerMaclaurin.Ktilde τ / (d : ℝ) ^ 4 := by
    field_simp
  have hmul : q * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ) + τ / 2 / (d : ℝ) ^ 2)
      = q * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ))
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
        - (log d - EulerMaclaurin.D τ - qs * Rate3.Phi τ d + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + 150 * (1 + τ) ^ 3 * log (2 + τ) / (d : ℝ) ^ 3
        + (Rate3.Pt τ ^ 2 * (1 + log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4 := by
  intro ε τ qs
  have h := main_eps4 B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hR := Rate4.R4_le τ hτ0
  have := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)
  linarith

/-- **Proposition 7.1** of rate_note4 (Lean form): all `τ`, closed-form `φ` -/
theorem main_eps4_all (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ + qs * Final.phiC τ + Rate2.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + 1300 * (1 + τ) ^ 3 * log (2 + τ) / (d : ℝ) ^ 3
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
    have hR := Rate4.R4_le τ hτ0.le
    have hR' : Rate4.R4 τ / (d : ℝ) ^ 3 ≤ 1300 * (1 + τ) ^ 3 * log (2 + τ) / (d : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have hc := Rate4.d4_coeff_le τ (log d) hτ0.le hlogd0
    have hc' : ((Rate3.Pt τ * (1 + log d) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / (d : ℝ) ^ 4
        ≤ 9 * (1 + τ) ^ 4 * (1 + log d) ^ 2 / (d : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right hc (by positivity)
    linarith
  · rw [not_le] at hτd
    have hd8τ : (d : ℝ) < 8 * τ := by linarith
    have hsc := Rate4.alltau_scalar d τ hdR hd8τ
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
    have hgd : Rate2.g τ / (d : ℝ) ^ 2 ≤ 11 / 24 * (1 + τ) ^ 2 / (d : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hgle (by positivity)
    have hgd0 : 0 ≤ Rate2.g τ / (d : ℝ) ^ 2 := div_nonneg hgnn (by positivity)
    have hlogd8 : log d ≤ log (8 * τ) := Real.log_le_log hd0 hd8τ.le
    have hlog1τ : log (1 + τ) ≤ log (8 * τ) := Real.log_le_log (by linarith) (by linarith)
    obtain ⟨hXlo, hXhi⟩ := abs_le.mp hqsphi
    rw [abs_le]
    constructor
    · linarith
    · linarith

end Main
