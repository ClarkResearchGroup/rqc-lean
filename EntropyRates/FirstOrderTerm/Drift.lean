import EntropyRates.FirstOrderTerm.Defs
import ExactEntropy.Tools.PowerSumBounds
import RqcLean.Analysis.LogTaylor
import RqcLean.Analysis.Monotone
import RqcLean.Spectral.PowerSums
import RqcLean.Haar.Twirl3

/-!
# Rate note 3, §3: the exact first-order drift (`lem:drift`, l. 146–161)

* `zeta_exact` (v2 Prop. 28, exact form): `ζ_m − 1 = −a_m(1 − q_sσ_m + r_m)`, `0 ≤ r_m ≤ ε′`, `a_m = κ(m−1)/d`
  (from `OneStep.pivR_integrated`: `E₃(m)/a_m = q_sσ_m` is algebra);
* `zeta_log_drift`: `log ζ_m = −a_m(1 − q_sσ_m + ϱ_m)`, `|ϱ_m| ≤ c(ε)` (the log step of `OneStep.pivot_rel_log`:
  `|η_m − η′_m| ≤ κ(1+ρ_m)²`, `ρ_m ≤ ε + ε′`);
* `sig_bounds`: `0 ≤ σ_m ≤ 1`, `σ_m ≤ 1.016(m−1)/d` (`d ≥ 16`);
* **`drift`** (Lemma 3.1): `|ζ_m^t − z_m(1 + q_s x_mσ_m)| ≤ z_m(x_m c + x_m²η̄²e^{x_mη̄}/2)` and
  `|ζ_m^t − z_m| ≤ z_m x_m η̄ e^{x_mη̄}` (`ζ_m^t = z_m e^s`, `|s| ≤ x_mη̄`, `|e^s − 1 − s| ≤ s²e^{|s|}/2`);
* `g1_exact` (v2 Lemma 29, signed): `g₁ = (κ(d−1)/(2d²))(1 − 2q_s/(3(d+2)) + ϱ₁)`, `0 ≤ ϱ₁ ≤ ε²/(6(1−ε)³)`
  (reopen `OneStep.m1P_rel`: `E u³ = h₃`, fourth-order Taylor remainder of `(1+u)log(1+u)` is `≥ 0`);
* `cE_le`, `etab_le`: `c(ε) ≤ 2.1ε²` (`CleanFromExplicit.cPivot_le`), `η̄ ≤ 0.0323`.
-/

open MeasureTheory Real

noncomputable section

namespace FirstOrderTerm

section scalar

theorem cE_le {d : ℕ} (hd : 16 ≤ d) (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c ≤ 1 / 33) :
    0 ≤ cE d c ∧ cE d c ≤ 2.1 * Rqc.PowerSums.ε c ^ 2 := by
  have hε0 : 0 ≤ Rqc.PowerSums.ε c := Rqc.PowerSums.eps_nonneg c
  have h1 : 0 < 1 - Rqc.PowerSums.ε c := by linarith
  have hκ0 : 0 ≤ Rqc.PowerSums.κ d c := by
    unfold Rqc.PowerSums.κ
    have : (1 : ℝ) < (d : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have := Rqc.PowerSums.p2_nonneg c
    positivity
  have hρ0 : 0 ≤ Rqc.PowerSums.ε c + Coefficient.epsP c := by unfold Coefficient.epsP; positivity
  refine ⟨?_, ?_⟩
  · unfold cE CleanFromExplicit.cPivot; positivity
  · exact CleanFromExplicit.cPivot_le _ _ _ hε hκ0 (PowerSums.κ_le_eps hd c) hρ0
      (by unfold Coefficient.epsP; exact le_rfl)

theorem etab_le {d : ℕ} (hd : 16 ≤ d) (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c ≤ 1 / 33)
    (hp2 : 0 < Rqc.PowerSums.p c 2) :
    0 ≤ etab d c ∧ etab d c ≤ Rqc.PowerSums.ε c + 2.1 * Rqc.PowerSums.ε c ^ 2 ∧ etab d c ≤ 0.0323 := by
  obtain ⟨hc0, hc⟩ := cE_le hd c hε
  have hε0 : 0 ≤ Rqc.PowerSums.ε c := Rqc.PowerSums.eps_nonneg c
  have hq0 : 0 ≤ Coefficient.qq c := div_nonneg (abs_nonneg _) hp2.le
  have hq : Coefficient.qq c ≤ Rqc.PowerSums.ε c := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le c)
  unfold etab
  refine ⟨by positivity, by linarith, ?_⟩
  nlinarith

theorem abs_qs {d : ℕ} (c : Fin d → ℝ) : |qs c| = Coefficient.qq c := by
  unfold qs Coefficient.qq; rw [abs_div, abs_of_nonneg (Rqc.PowerSums.p2_nonneg c)]

/-- `0 ≤ σ_m ≤ 1` and `σ_m ≤ (256/252)(m−1)/d ≤ 1.016(m−1)/d` for `2 ≤ m ≤ d`, `d ≥ 16` -/
theorem sig_bounds (d m : ℕ) (hd : 16 ≤ d) (hm : 2 ≤ m) (hmd : m ≤ d) :
    0 ≤ sig d m ∧ sig d m ≤ 1 ∧ sig d m ≤ 1.016 * ((m : ℝ) - 1) / d := by
  have hd' : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h0, h1⟩ := OneStep.pivR_sigma_mem (d := d) (by omega) m hm hmd
  refine ⟨h0, h1, ?_⟩
  unfold sig
  have hd24 : (0 : ℝ) < (d : ℝ) ^ 2 - 4 := by nlinarith
  rw [div_le_div_iff₀ hd24 (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - 1)
    (by nlinarith : (0 : ℝ) ≤ 0.016 * (d : ℝ) ^ 2 - 4.064)]

/-- `|e^s − 1 − s| ≤ s² e^{|s|}/2` -/
theorem drift_exp_taylor2 (s : ℝ) : |exp s - 1 - s| ≤ s ^ 2 * exp |s| / 2 := by
  have h0 : 0 ≤ exp s - 1 - s := by linarith [add_one_le_exp s]
  rw [abs_of_nonneg h0]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have := Rqc.nonneg_of_deriv2_nonneg (a := 0) le_rfl
      (f := fun x => x ^ 2 * exp x / 2 - (exp x - 1 - x))
      (f1 := fun x => x * exp x + x ^ 2 * exp x / 2 - exp x + 1)
      (f2 := fun x => exp x * (2 * x + x ^ 2 / 2))
      (fun x _ => by
        have := (((hasDerivAt_pow 2 x).mul (hasDerivAt_exp x)).div_const 2).sub
          (((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x))
        convert this using 1
        · funext z; simp
        · norm_num [id]; try ring)
      (fun x _ => by
        have := ((((hasDerivAt_id x).mul (hasDerivAt_exp x)).add
          (((hasDerivAt_pow 2 x).mul (hasDerivAt_exp x)).div_const 2)).sub
            (hasDerivAt_exp x)).add_const 1
        convert this using 1
        · funext z; simp
        · norm_num [id]; try ring)
      (fun x hx => by have : (0 : ℝ) < x := hx; positivity) (by simp) (by simp) hs
    have h3 : 0 ≤ s ^ 2 * exp s / 2 - (exp s - 1 - s) := this
    linarith
  · have hy : 0 ≤ -s := by linarith
    have := Rqc.nonneg_of_deriv2_nonneg (a := 0) le_rfl
      (f := fun y => y ^ 2 / 2 - (exp (-y) - 1 + y))
      (f1 := fun y => y + exp (-y) - 1)
      (f2 := fun y => 1 - exp (-y))
      (fun y _ => by
        have := ((hasDerivAt_pow 2 y).div_const 2).sub
          ((((hasDerivAt_id y).neg.exp).sub_const 1).add (hasDerivAt_id y))
        convert this using 1
        · funext z; simp
        · norm_num [id]; try ring)
      (fun y _ => by
        have := ((hasDerivAt_id y).add ((hasDerivAt_id y).neg.exp)).sub_const 1
        convert this using 1
        · funext z; simp
        · norm_num [id]; try ring)
      (fun y hy => by
        have : exp (-y) ≤ 1 := by rw [exp_le_one_iff]; have : (0 : ℝ) < y := hy; linarith
        linarith) (by simp) (by simp) hy
    have h3 : 0 ≤ (-s) ^ 2 / 2 - (exp (-(-s)) - 1 + -s) := this
    rw [neg_neg] at h3
    have h1 : 1 ≤ exp |s| := one_le_exp (abs_nonneg _)
    have h2 : s ^ 2 / 2 ≤ s ^ 2 * exp |s| / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      linarith
    have : (-s) ^ 2 = s ^ 2 := by ring
    linarith

end scalar

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- v2 Prop. 28, exact: `ζ_m − 1 = −a_m(1 − q_sσ_m + r_m)`, `0 ≤ r_m ≤ ε′` -/
theorem zeta_exact (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ Coefficient.epsP (Setting.stepC B) ∧
      OneStep.zeta B m - 1 = -(Rqc.PowerSums.κ d (Setting.stepC B) * ((m : ℝ) - 1) / d)
        * (1 - qs (Setting.stepC B) * sig d m + r) := by
  have hk : m - 1 < d := by omega
  have hc0 := Setting.sum_stepC B htr
  set c : Fin d → ℝ := Setting.stepC B with hc
  obtain ⟨G, hG1, hG2, hI⟩ := OneStep.pivR_integrated c hc0 hd hε (m - 1) hk
  have hI' : OneStep.zeta B m - 1 = -((((m - 1 : ℕ) : ℝ)) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1))
      + ((m - 1 : ℕ) : ℝ) * (d * ((m - 1 : ℕ) : ℝ) - 2) * Rqc.PowerSums.p c 3
        / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)) + G := by
    rw [OneStep.zeta_eq_zetaP, OneStep.zetaP_eq_one_add _ _ hk]
    exact hI
  have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hmc] at hG1 hI'
  have hε0 := Rqc.PowerSums.eps_nonneg c
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hd24 : (0 : ℝ) < (d : ℝ) ^ 2 - 4 := by nlinarith
  set A := Rqc.PowerSums.κ d c * ((m : ℝ) - 1) / d with hA
  have hAeq : A = ((m : ℝ) - 1) * Rqc.PowerSums.p c 2 / ((d : ℝ) ^ 2 - 1) := by
    rw [hA]; unfold Rqc.PowerSums.κ; field_simp
  have hApos : 0 < A := by
    rw [hAeq]; exact div_pos (mul_pos (by linarith) hp2) hd21
  have hE3 : ((m : ℝ) - 1) * (d * ((m : ℝ) - 1) - 2) * Rqc.PowerSums.p c 3
      / (((d : ℝ) - 2) * (d - 1) * (d + 1) * (d + 2)) = A * (qs c * sig d m) := by
    rw [hAeq]
    unfold qs sig
    have h1 : (d : ℝ) - 2 ≠ 0 := by linarith
    have h2 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (d : ℝ) + 1 ≠ 0 := by linarith
    have h4 : (d : ℝ) + 2 ≠ 0 := by linarith
    have h5 : (d : ℝ) ^ 2 - 1 ≠ 0 := hd21.ne'
    have h6 : (d : ℝ) ^ 2 - 4 ≠ 0 := hd24.ne'
    field_simp
    ring
  rw [← hAeq] at hG1 hI'
  rw [hE3] at hI'
  refine ⟨-G / A, ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith) hApos.le
  · rw [div_le_iff₀ hApos]
    unfold Coefficient.epsP
    linarith
  · rw [hI']
    field_simp
    ring

/-- the log form: `ζ_m > 0` and `|log ζ_m + a_m(1 − q_sσ_m)| ≤ a_m c(ε)` -/
theorem zeta_log_drift (htr : (Setting.stepMat B).trace.re = d) (hd : 3 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    0 < OneStep.zeta B m ∧
      |Real.log (OneStep.zeta B m)
          + Rqc.PowerSums.κ d (Setting.stepC B) * ((m : ℝ) - 1) / d * (1 - qs (Setting.stepC B) * sig d m)|
        ≤ Rqc.PowerSums.κ d (Setting.stepC B) * ((m : ℝ) - 1) / d * cE d (Setting.stepC B) := by
  obtain ⟨r, hr0, hr1, hz⟩ := zeta_exact B htr hd hε hp2 m hm hmd
  set c : Fin d → ℝ := Setting.stepC B with hc
  have hε0 := Rqc.PowerSums.eps_nonneg c
  have hκpos := Rqc.PowerSums.κ_pos (by omega) c hp2
  have hκ2 := Rqc.PowerSums.κ_le_two (by omega) c
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set κ := Rqc.PowerSums.κ d c with hκdef
  set a := κ * ((m : ℝ) - 1) / d with ha_def
  have ha : 0 < a := div_pos (mul_pos hκpos (by linarith)) hd0
  have haκ : a ≤ κ := by
    rw [ha_def, div_le_iff₀ hd0]
    nlinarith
  obtain ⟨hσ0, hσ1⟩ := OneStep.pivR_sigma_mem (d := d) hd m hm hmd
  have hq : |qs c| ≤ Rqc.PowerSums.ε c := by
    rw [abs_qs]; exact (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le c)
  have hqs : |qs c * sig d m| ≤ Rqc.PowerSums.ε c := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ sig d m from hσ0)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hσ1).trans hq
  have hε'le : Coefficient.epsP c ≤ 1 / 1000 := by
    unfold Coefficient.epsP
    rw [div_le_iff₀ (by linarith)]; nlinarith
  set ρ := Rqc.PowerSums.ε c + Coefficient.epsP c with hρ
  have hη : |1 - qs c * sig d m + r| ≤ 1 + ρ := by
    have := abs_le.1 hqs
    rw [abs_le]; constructor <;> linarith
  set y := OneStep.zeta B m - 1 with hy_def
  have hzy : OneStep.zeta B m = 1 + y := by rw [hy_def]; ring
  have hyabs : |y| ≤ a * (1 + ρ) := by
    rw [hz, abs_mul, abs_neg, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hη ha.le
  have hy12 : |y| ≤ 1 / 2 := by
    refine hyabs.trans ?_
    have : 1 + ρ ≤ 2 := by linarith
    nlinarith
  have hy1 : -1 / 2 ≤ y := by have := (abs_le.mp hy12).1; linarith
  have hpos : 0 < 1 + y := by linarith
  rw [hzy]
  refine ⟨hpos, ?_⟩
  have hR := Rqc.abs_log_one_add_sub_le_sq y hy1
  set R := Real.log (1 + y) - y with hR_def
  have hsplit : Real.log (1 + y) + a * (1 - qs c * sig d m) = R - a * r := by
    have : y = -a * (1 - qs c * sig d m + r) := hz
    rw [hR_def, this]; ring
  rw [hsplit]
  have hy2 : y ^ 2 ≤ a * (κ * (1 + ρ) ^ 2) := by
    calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      _ ≤ (a * (1 + ρ)) ^ 2 := by gcongr
      _ = a * (a * (1 + ρ) ^ 2) := by ring
      _ ≤ a * (κ * (1 + ρ) ^ 2) := by gcongr
  have hcE : cE d c = Coefficient.epsP c + κ * (1 + ρ) ^ 2 := by
    unfold cE CleanFromExplicit.cPivot Coefficient.epsP; rfl
  rw [hcE]
  calc |R - a * r| ≤ |R| + |a * r| := abs_sub _ _
    _ ≤ a * (κ * (1 + ρ) ^ 2) + a * Coefficient.epsP c := by
        rw [abs_of_nonneg (mul_nonneg ha.le hr0)]
        have := mul_le_mul_of_nonneg_left hr1 ha.le
        linarith
    _ = a * (Coefficient.epsP c + κ * (1 + ρ) ^ 2) := by ring

/-- **Lemma 3.1** (drift), `2 ≤ m ≤ d`, `τ = κt` -/
theorem drift (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d) :
    let τ := Rqc.PowerSums.κ d (Setting.stepC B) * t
    let x := xm d τ m
    let ηb := etab d (Setting.stepC B)
    |OneStep.zeta B m ^ t - Covariance.zB d τ m * (1 + qs (Setting.stepC B) * x * sig d m)|
        ≤ Covariance.zB d τ m * (x * cE d (Setting.stepC B) + x ^ 2 * ηb ^ 2 * exp (x * ηb) / 2)
      ∧ |OneStep.zeta B m ^ t - Covariance.zB d τ m| ≤ Covariance.zB d τ m * x * ηb * exp (x * ηb) := by
  intro τ x ηb
  obtain ⟨hζ, hlog⟩ := zeta_log_drift B htr (by omega) hε hp2 m hm hmd
  set c : Fin d → ℝ := Setting.stepC B with hc
  have hκ0 := (Rqc.PowerSums.κ_pos (by omega) c hp2).le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨hcE0, -⟩ := cE_le hd c hε
  obtain ⟨hηb0, -, -⟩ := etab_le hd c hε hp2
  obtain ⟨hσ0, hσ1, -⟩ := sig_bounds d m hd hm hmd
  set a := Rqc.PowerSums.κ d c * ((m : ℝ) - 1) / d with ha_def
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hκ0 (by linarith)) hd0.le
  have hx : x = t * a := by
    show xm d τ m = _
    unfold xm; rw [ha_def]; ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  set e := Real.log (OneStep.zeta B m) + a * (1 - qs c * sig d m) with he_def
  have hte : |t * e| ≤ x * cE d c := by
    rw [abs_mul, abs_of_nonneg ht0, hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog ht0
  set s := x * (qs c * sig d m) + t * e with hs_def
  have hz : Covariance.zB d τ m = exp (-x) := by
    unfold Covariance.zB; congr 1; show _ = -(xm d τ m); unfold xm; ring
  have hζt : OneStep.zeta B m ^ t = Covariance.zB d τ m * exp s := by
    have h1 : OneStep.zeta B m ^ t = exp (t * Real.log (OneStep.zeta B m)) := by
      rw [Real.exp_nat_mul, Real.exp_log hζ]
    rw [h1, hz, ← exp_add]
    congr 1
    rw [hs_def, he_def, hx]; ring
  have hq : |qs c| = Coefficient.qq c := abs_qs c
  have hqσ : |x * (qs c * sig d m)| ≤ x * Coefficient.qq c := by
    rw [abs_mul, abs_of_nonneg hx0, abs_mul, hq, abs_of_nonneg hσ0]
    apply mul_le_mul_of_nonneg_left _ hx0
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hp2.le) hσ1
  have hsabs : |s| ≤ x * ηb := by
    have : ηb = Coefficient.qq c + cE d c := rfl
    rw [this, hs_def]
    calc |x * (qs c * sig d m) + t * e| ≤ |x * (qs c * sig d m)| + |t * e| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hexp : exp |s| ≤ exp (x * ηb) := exp_le_exp.2 hsabs
  have hs2 : s ^ 2 ≤ (x * ηb) ^ 2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hsabs 2
  have hz0 : 0 < Covariance.zB d τ m := by rw [hz]; exact exp_pos _
  rw [hζt]
  constructor
  · have e1 : Covariance.zB d τ m * exp s - Covariance.zB d τ m * (1 + qs c * x * sig d m)
        = Covariance.zB d τ m * ((exp s - 1 - s) + t * e) := by rw [hs_def]; ring
    rw [e1, abs_mul, abs_of_pos hz0]
    apply mul_le_mul_of_nonneg_left _ hz0.le
    have h1 := drift_exp_taylor2 s
    have h2 : s ^ 2 * exp |s| ≤ (x * ηb) ^ 2 * exp (x * ηb) :=
      mul_le_mul hs2 hexp (exp_pos _).le (sq_nonneg _)
    calc |exp s - 1 - s + t * e| ≤ |exp s - 1 - s| + |t * e| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  · have e1 : Covariance.zB d τ m * exp s - Covariance.zB d τ m = Covariance.zB d τ m * (exp s - 1) := by ring
    rw [e1, abs_mul, abs_of_pos hz0, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hz0.le
    calc |exp s - 1| ≤ |s| * exp |s| := Covariance.cc_exp_sub_one s
      _ ≤ x * ηb * exp (x * ηb) := mul_le_mul hsabs hexp (exp_pos _).le (by positivity)
      _ = x * (ηb * exp (x * ηb)) := by ring

/-- v2 Lemma 29, signed: `g₁ = (κ(d−1)/(2d²))(1 − 2q_s/(3(d+2)) + ϱ₁)`, `0 ≤ ϱ₁ ≤ ε²/(6(1−ε)³)` -/
theorem g1_exact {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (htr : (Setting.stepMat B).trace.re = (k + 1 : ℕ)) (hd : 3 ≤ k + 1)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2) :
    ∃ ϱ : ℝ, 0 ≤ ϱ ∧ ϱ ≤ Rqc.PowerSums.ε (Setting.stepC B) ^ 2 / (6 * (1 - Rqc.PowerSums.ε (Setting.stepC B)) ^ 3)
      ∧ Covariance.g1 B = Rqc.PowerSums.κ (k + 1) (Setting.stepC B) * (((k + 1 : ℕ) : ℝ) - 1)
          / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)
          * (1 - 2 * qs (Setting.stepC B) / (3 * (((k + 1 : ℕ) : ℝ) + 2)) + ϱ) := by
  have hc0 := Setting.sum_stepC B htr
  set c : Fin (k + 1) → ℝ := Setting.stepC B with hc
  set d : ℝ := ((k + 1 : ℕ) : ℝ) with hdd
  have hd' : (3 : ℝ) ≤ d := by rw [hdd]; exact_mod_cast hd
  have hε1 : Rqc.PowerSums.ε c < 1 := by linarith
  have hε0 : 0 ≤ Rqc.PowerSums.ε c := norm_nonneg c
  set A : ℝ := Rqc.PowerSums.κ (k + 1) c * (d - 1) / (2 * d ^ 2) with hA
  have hAeq : A = Rqc.PowerSums.p c 2 / (2 * d * ((d : ℝ) + 1)) := OneStep.pm1_kappa_form (by omega) c
  have hApos : 0 < A := by rw [hAeq]; positivity
  have hc1 : Continuous (OneStep.pm1u c) := OneStep.pm1u_continuous c
  have hE1 : ∫ U, OneStep.pm1u c U ∂Rqc.haarU = 0 := Rqc.Cubic.E_diag hc0 0
  have hE2 : ∫ U, OneStep.pm1u c U ^ 2 ∂Rqc.haarU = 2 * A := by
    rw [Rqc.Cubic.E_diag_sq hc0 (by omega) 0, hAeq, hdd]
    field_simp
  have hE3 : ∫ U, OneStep.pm1u c U ^ 3 ∂Rqc.haarU
      = 2 * Rqc.PowerSums.p c 3 / ((d : ℝ) * (d + 1) * (d + 2)) :=
    Rqc.Cubic.E_diag_cube hc0 hd 0
  set K : ℝ := Rqc.PowerSums.ε c ^ 2 / (12 * (1 - Rqc.PowerSums.ε c) ^ 3) with hK
  have hFb : ∀ U, 0 ≤ OneStep.pm1F (OneStep.pm1u c U)
      ∧ OneStep.pm1F (OneStep.pm1u c U) ≤ K * OneStep.pm1u c U ^ 2 := fun U =>
    OneStep.pm1F_bounds_crude hε1 (OneStep.pm1u_abs_le c U)
  have hFc : Continuous fun U => OneStep.pm1F (OneStep.pm1u c U) := by
    unfold OneStep.pm1F
    have hw : Continuous fun U => 1 + OneStep.pm1u c U := continuous_const.add hc1
    have hwpos : ∀ U, 1 + OneStep.pm1u c U ≠ 0 := fun U => by
      have := abs_le.1 ((OneStep.pm1u_abs_le c U).trans hε); linarith [this.1]
    exact (((hw.mul (hw.log hwpos)).sub hc1).sub ((hc1.pow 2).div_const 2)).add
      ((hc1.pow 3).div_const 6)
  set Bi : ℝ := ∫ U, OneStep.pm1F (OneStep.pm1u c U) ∂Rqc.haarU with hB
  have hB0 : 0 ≤ Bi := integral_nonneg fun U => (hFb U).1
  have hB1 : Bi ≤ K * (2 * A) := by
    rw [← hE2, ← integral_const_mul]
    exact integral_mono (Rqc.integrable_haarU_of_continuous _ hFc)
      (Rqc.integrable_haarU_of_continuous _ (continuous_const.mul (hc1.pow 2))) fun U => (hFb U).2
  have hg : Covariance.g1 B = A - Rqc.PowerSums.p c 3 / (3 * d * (d + 1) * (d + 2)) + Bi := by
    show ∫ U, (1 + OneStep.pm1u c U) * Real.log (1 + OneStep.pm1u c U) ∂Rqc.haarU = _
    have hpt : ∀ U, (1 + OneStep.pm1u c U) * Real.log (1 + OneStep.pm1u c U)
        = OneStep.pm1u c U + (1 / 2) * OneStep.pm1u c U ^ 2 - (1 / 6) * OneStep.pm1u c U ^ 3
          + OneStep.pm1F (OneStep.pm1u c U) := by
      intro U; simp only [OneStep.pm1F]; ring
    simp_rw [hpt]
    have i1 : Integrable (fun U => OneStep.pm1u c U) Rqc.haarU :=
      Rqc.integrable_haarU_of_continuous _ hc1
    have i2 : Integrable (fun U => (1 / 2 : ℝ) * OneStep.pm1u c U ^ 2) Rqc.haarU :=
      Rqc.integrable_haarU_of_continuous _ (continuous_const.mul (hc1.pow 2))
    have i3 : Integrable (fun U => (1 / 6 : ℝ) * OneStep.pm1u c U ^ 3) Rqc.haarU :=
      Rqc.integrable_haarU_of_continuous _ (continuous_const.mul (hc1.pow 3))
    have i4 := Rqc.integrable_haarU_of_continuous _ hFc
    have i12 : Integrable (fun U => OneStep.pm1u c U + (1 / 2 : ℝ) * OneStep.pm1u c U ^ 2)
      Rqc.haarU := i1.add i2
    have i123 : Integrable (fun U => OneStep.pm1u c U + (1 / 2 : ℝ) * OneStep.pm1u c U ^ 2
        - (1 / 6 : ℝ) * OneStep.pm1u c U ^ 3) Rqc.haarU := i12.sub i3
    rw [integral_add i123 i4, integral_sub i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, hE1, hE2, hE3, ← hB]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨Bi / A, div_nonneg hB0 hApos.le, ?_, ?_⟩
  · rw [div_le_iff₀ hApos]
    calc Bi ≤ K * (2 * A) := hB1
      _ = Rqc.PowerSums.ε c ^ 2 / (6 * (1 - Rqc.PowerSums.ε c) ^ 3) * A := by
        rw [hK]; have : (1 - Rqc.PowerSums.ε c) ^ 3 ≠ 0 := by positivity
        field_simp; ring
  · rw [hg, hAeq]
    unfold qs
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp

end FirstOrderTerm
