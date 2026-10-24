import EntropyRates.Coefficient.BrownianComparison
import RqcLean.Spectral.Master
import EntropyRates.Coefficient.BrownianExpansions
import EntropyRates.Coefficient.Decomposition
import EntropyRates.Covariance.KBound
import RqcLean.Spectral.PowerSums

/-!
# Rate note 2, §7: proof of Theorem 1 and Corollary 1.3 (l. 94–130, 637–667)

* `varZ_VB`: `|Var Z − V_B| ≤ 0.0046ε²` (l. 648–650; `Var Z = ((d+1)/(2d))(1+y)^t + ((d−1)/(2d))(1−y′)^t − 1`,
  `Covariance.cc_pow_plus`, `Covariance.cc_pow_minus`);
* `g_eq`, `ffun_eq`: `g = f − δD`, `f = c − τ²/4 − (τ²/2)D` (eq. (g); `τ ≠ 0`);
* `Rcoef_le`: `R(τ) ≤ 380(1+τ)⁵` (envelope, l. 660–667).

`Main.main_coeff` (**Theorem 1**, the second-order `O(q + ε²)` version), `Main.main_coeff_envelope`
and `Main.fluct_coeff` (**Corollary 1.3**) were superseded by the exact first-order term of rate
note 3 (`Main.main_eps2`, `main_eps2_envelope`, `Main.fluct_eps2` in `FirstOrderTerm/Main.lean`); removed.
-/

open MeasureTheory Real Setting

noncomputable section

namespace Coefficient

/-- eq. (g): `g = f − δD` -/
theorem g_eq (τ : ℝ) : g τ = ffun τ - EulerMaclaurin.δD τ := by
  unfold g ffun EulerMaclaurin.δD; ring

/-- eq. (g): `f = c − τ²/4 − (τ²/2)D` for `τ ≠ 0` (`(τ²/2)D = (τ²/2)Ein − τ²/2 + τ(1−e^{−τ})/2`) -/
theorem ffun_eq (τ : ℝ) (hτ : τ ≠ 0) :
    ffun τ = cfun τ - τ ^ 2 / 4 - τ ^ 2 / 2 * EulerMaclaurin.D τ := by
  rw [D_eq_Ein]; unfold ffun cfun; field_simp; ring

/-- the envelope (l. 660–667): with `T = 1+τ`, `log(1+τ) ≤ τ`, `s_τ² ≤ 11.92τT`, `s_τ ≤ 3.44T`,
`M_τ ≤ 2.998T²`, `√M_τ ≤ 1.732T`, `τ(17.5+8.7τ) ≤ 8.71T²`, `K(τ)/16 ≤ 0.0002T⁵`
(`Covariance.K_le_rate`): `R ≤ (312 + 54.2 + 6.4 + 6.28 + 0.0002)T⁵ ≤ 380T⁵`. Numerically `R ≤ 278T⁵`. -/
theorem Rcoef_le (τ : ℝ) (hτ : 0 ≤ τ) : Rcoef τ ≤ 380 * (1 + τ) ^ 5 := by
  have hT1 : (1 : ℝ) ≤ 1 + τ := by linarith only [hτ]
  have hτT : τ ≤ 1 + τ := by linarith only []
  have hT3le5 : (1 + τ) ^ 3 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT4le5 : (1 + τ) ^ 4 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT1 (by norm_num)
  have hτ3le5 : τ ^ 3 ≤ (1 + τ) ^ 5 := (pow_le_pow_left₀ hτ hτT 3).trans hT3le5
  have hlog : Real.log (1 + τ) ≤ τ := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + τ by linarith only [hτ])
    linarith only [h]
  -- `√τ ≤ (1+τ)/2`
  have hS0 : 0 ≤ √τ := Real.sqrt_nonneg τ
  have hS2 : √τ ^ 2 = τ := Real.sq_sqrt hτ
  have hSTle : √τ ≤ (1 + τ) / 2 := by nlinarith only [hS2, sq_nonneg (√τ - 1), hS2, hS0]
  -- `s_τ ≤ 3.44(1+τ)`, `s_τ ≥ 0`, `s_τ² ≤ 11.92τ(1+τ)`
  have hsT0 : 0 ≤ sT τ := by unfold sT; positivity
  have hsT_le : sT τ ≤ 3.44 * (1 + τ) := by unfold sT; nlinarith only [hτ, hSTle, hSTle, hS0]
  have hτS : τ * √τ ≤ τ * ((1 + τ) / 2) := mul_le_mul_of_nonneg_left hSTle hτ
  have hsT2_le : sT τ ^ 2 ≤ 11.92 * τ * (1 + τ) := by
    unfold sT
    have hexpand : (3.25 * τ + 0.373 * √τ) ^ 2
        = 10.5625 * τ ^ 2 + 2.4245 * (τ * √τ) + 0.139129 * √τ ^ 2 := by ring
    rw [hexpand, hS2]
    nlinarith only [hτ, hτS, hτS]
  -- `M_τ ≤ 2.999(1+τ)²`, `√M_τ ≤ 1.7321(1+τ)`
  have hexp34 : exp (3 / 4 : ℝ) ≤ 2.1171 := FluctSimple.exp_three_quarters
  have hMT0 : 0 ≤ MT τ := by unfold MT; positivity
  have hMT_le : MT τ ≤ 2.999 * (1 + τ) ^ 2 := by
    unfold MT
    have h1 : (0 : ℝ) ≤ 1 + 1.19 * τ := by linarith only [hτ]
    have h2 : (1 + 1.19 * τ) ^ 2 ≤ (1.19 * (1 + τ)) ^ 2 :=
      pow_le_pow_left₀ h1 (by linarith only []) 2
    have hexpnn : (0 : ℝ) ≤ exp (3 / 4 : ℝ) := (exp_pos _).le
    calc exp (3 / 4 : ℝ) * (1 + 1.19 * τ) ^ 2
        ≤ 2.1171 * (1 + 1.19 * τ) ^ 2 := mul_le_mul_of_nonneg_right hexp34 (by positivity)
      _ ≤ 2.1171 * (1.19 * (1 + τ)) ^ 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2.999 * (1 + τ) ^ 2 := by nlinarith only [hτ, hsT2_le, sq_nonneg (1 + τ)]
  have hsqrtMT_le : √(MT τ) ≤ 1.7321 * (1 + τ) := by
    have hbound : MT τ ≤ (1.7321 * (1 + τ)) ^ 2 := by nlinarith only [hτ, hsT2_le, hMT_le, hMT_le, sq_nonneg (1 + τ)]
    have h2 := Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.7321 * (1 + τ))] at h2
  -- `√(s_τ) ≤ 1.8548(1+τ)`
  have hsT_le2 : sT τ ≤ 3.44 * (1 + τ) ^ 2 := by nlinarith only [hsT_le, hsT2_le, hsT_le, hT1]
  have hsqrtsT_le : √(sT τ) ≤ 1.8548 * (1 + τ) := by
    have hbound : sT τ ≤ (1.8548 * (1 + τ)) ^ 2 := by nlinarith only [hτ, hsT_le, hsT2_le, hsT_le2, sq_nonneg (1 + τ)]
    have h2 := Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.8548 * (1 + τ))] at h2
  -- Term 1: `0.084(1+τ)³ ≤ 0.084(1+τ)⁵`
  have hP1 : 0.084 * (1 + τ) ^ 3 ≤ 0.084 * (1 + τ) ^ 5 := by nlinarith only [hT3le5, hT3le5]
  -- Term 2: `(0.635 ℓ_τ + 3.840)(1+τ)³ + τ³ ≤ 6.2(1+τ)⁵`
  have hellT_le : ellT τ ≤ 1.134 + τ := by unfold ellT; linarith only [hlog, hlog]
  have hP2 : (0.635 * ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3 ≤ 6.2 * (1 + τ) ^ 5 := by
    have hc : 0.635 * ellT τ + 3.840 ≤ 4.56009 + 0.635 * τ := by nlinarith only [hellT_le, hellT_le]
    have step1 : (0.635 * ellT τ + 3.840) * (1 + τ) ^ 3
        ≤ (4.56009 + 0.635 * τ) * (1 + τ) ^ 3 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have step2 : (4.56009 + 0.635 * τ) * (1 + τ) ^ 3
        ≤ 4.56009 * (1 + τ) ^ 3 + 0.635 * (1 + τ) ^ 4 := by
      have : 0.635 * τ * (1 + τ) ^ 3 ≤ 0.635 * (1 + τ) ^ 4 := by
        have h4 : τ * (1 + τ) ^ 3 ≤ (1 + τ) * (1 + τ) ^ 3 :=
          mul_le_mul_of_nonneg_right hτT (by positivity)
        nlinarith only [h4, h4]
      nlinarith only [this, this]
    have step3 : 4.56009 * (1 + τ) ^ 3 + 0.635 * (1 + τ) ^ 4 ≤ 5.196 * (1 + τ) ^ 5 := by
      nlinarith only [hT3le5, hT4le5, step2, hT3le5, hT4le5]
    linarith only [hT3le5, hT4le5, hτ3le5, step1, step2, step1, step2, step3, hτ3le5]
  -- Term 3: `K(τ)/16 ≤ 0.001(1+τ)⁵`
  have hK := Covariance.K_le_rate τ hτ
  have hP3 : EulerMaclaurin.K τ / 16 ≤ 0.001 * (1 + τ) ^ 5 := by
    have hτ4 : τ ^ 4 ≤ (1 + τ) ^ 4 := pow_le_pow_left₀ hτ hτT 4
    have hfac : (1.84 + 0.2 * τ) ≤ 2.04 * (1 + τ) := by linarith only [hτ]
    have hfacnn : (0 : ℝ) ≤ 1.84 + 0.2 * τ := by linarith only [hτ]
    have hτ4nn : (0 : ℝ) ≤ τ ^ 4 := by positivity
    have step : τ ^ 4 * (1.84 + 0.2 * τ) ≤ (1 + τ) ^ 4 * (2.04 * (1 + τ)) := by
      calc τ ^ 4 * (1.84 + 0.2 * τ) ≤ (1 + τ) ^ 4 * (1.84 + 0.2 * τ) :=
            mul_le_mul_of_nonneg_right hτ4 hfacnn
        _ ≤ (1 + τ) ^ 4 * (2.04 * (1 + τ)) := mul_le_mul_of_nonneg_left hfac (by positivity)
    have heq : (1 + τ) ^ 4 * (2.04 * (1 + τ)) = 2.04 * (1 + τ) ^ 5 := by ring
    rw [heq] at step
    have hK' : EulerMaclaurin.K τ ≤ τ ^ 4 * (1.84 + 0.2 * τ) / 720 := hK
    linarith only [hτ, hT3le5, hT4le5, hτ3le5, hK, hτ4, hK', step]
  -- Term 4: `1.06τ s_τ √M_τ ≤ 6.32(1+τ)⁵`
  have hP4 : 1.06 * τ * sT τ * √(MT τ) ≤ 6.32 * (1 + τ) ^ 5 := by
    have step1 : τ * sT τ ≤ τ * (3.44 * (1 + τ)) := mul_le_mul_of_nonneg_left hsT_le hτ
    have step1nn : (0 : ℝ) ≤ τ * sT τ := mul_nonneg hτ hsT0
    have step2 : (τ * sT τ) * √(MT τ) ≤ (τ * (3.44 * (1 + τ))) * (1.7321 * (1 + τ)) :=
      mul_le_mul step1 hsqrtMT_le (Real.sqrt_nonneg _) (by positivity)
    have step3 : τ * (3.44 * (1 + τ)) * (1.7321 * (1 + τ)) ≤ 5.958424 * (1 + τ) ^ 3 := by
      have heq : τ * (3.44 * (1 + τ)) * (1.7321 * (1 + τ)) = 5.958424 * (τ * (1 + τ) ^ 2) := by
        ring
      rw [heq]
      have h4 : τ * (1 + τ) ^ 2 ≤ (1 + τ) * (1 + τ) ^ 2 :=
        mul_le_mul_of_nonneg_right hτT (by positivity)
      nlinarith only [hτ, hsT2_le, h4]
    have step4 : (5.958424 : ℝ) * (1 + τ) ^ 3 ≤ 5.958424 * (1 + τ) ^ 5 := by
      nlinarith only [hT3le5, hT3le5]
    nlinarith only [hτ, hT3le5, hT4le5, hsT2_le, step2, step2, step3, step4]
  -- Term 5: `(17.5+8.7τ) s_τ² M_τ ≤ 312(1+τ)⁵`
  have hP5 : (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ ≤ 312 * (1 + τ) ^ 5 := by
    have hc0 : (0 : ℝ) ≤ 17.5 + 8.7 * τ := by linarith only [hτ]
    have step1 : (17.5 + 8.7 * τ) * sT τ ^ 2 ≤ (17.5 + 8.7 * τ) * (11.92 * τ * (1 + τ)) :=
      mul_le_mul_of_nonneg_left hsT2_le hc0
    have hq : τ * (17.5 + 8.7 * τ) ≤ 8.71 * (1 + τ) ^ 2 := by nlinarith only [sq_nonneg (τ - 4)]
    have step2 : (17.5 + 8.7 * τ) * (11.92 * τ * (1 + τ)) ≤ 103.8232 * (1 + τ) ^ 3 := by
      have heq : (17.5 + 8.7 * τ) * (11.92 * τ * (1 + τ))
          = 11.92 * (1 + τ) * (τ * (17.5 + 8.7 * τ)) := by ring
      rw [heq]
      have := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 11.92 * (1 + τ) by positivity)
      nlinarith only [this, this]
    have step1nn : (0 : ℝ) ≤ (17.5 + 8.7 * τ) * sT τ ^ 2 := by positivity
    have step3 : (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ ≤ 103.8232 * (1 + τ) ^ 3 * (2.999 * (1 + τ) ^ 2) :=
      mul_le_mul (step1.trans step2) hMT_le hMT0 (by positivity)
    have heq2 : (103.8232 : ℝ) * (1 + τ) ^ 3 * (2.999 * (1 + τ) ^ 2) = 311.3657768 * (1 + τ) ^ 5 := by
      ring
    linarith only [hT3le5, step1, step2, step1nn, step3, step3, heq2]
  -- Term 6: `2.83 s_τ^{3/2} M_τ ≤ 54.2(1+τ)⁵`
  have hP6 : 2.83 * (sT τ * √(sT τ)) * MT τ ≤ 54.2 * (1 + τ) ^ 5 := by
    have step1 : sT τ * √(sT τ) ≤ 3.44 * (1 + τ) * (1.8548 * (1 + τ)) :=
      mul_le_mul hsT_le hsqrtsT_le (Real.sqrt_nonneg _) (by positivity)
    have step1nn : (0 : ℝ) ≤ sT τ * √(sT τ) := mul_nonneg hsT0 (Real.sqrt_nonneg _)
    have heq1 : (3.44 : ℝ) * (1 + τ) * (1.8548 * (1 + τ)) = 6.380512 * (1 + τ) ^ 2 := by ring
    rw [heq1] at step1
    have step2 : 2.83 * (sT τ * √(sT τ)) ≤ 2.83 * (6.380512 * (1 + τ) ^ 2) :=
      mul_le_mul_of_nonneg_left step1 (by norm_num)
    have step2nn : (0 : ℝ) ≤ 2.83 * (sT τ * √(sT τ)) := by positivity
    have step3 : 2.83 * (sT τ * √(sT τ)) * MT τ
        ≤ 2.83 * (6.380512 * (1 + τ) ^ 2) * (2.999 * (1 + τ) ^ 2) :=
      mul_le_mul step2 hMT_le hMT0 (by positivity)
    have heq2 : (2.83 : ℝ) * (6.380512 * (1 + τ) ^ 2) * (2.999 * (1 + τ) ^ 2)
        = (2.83 * 6.380512 * 2.999) * (1 + τ) ^ 4 := by ring
    rw [heq2] at step3
    have hnum : (2.83 : ℝ) * 6.380512 * 2.999 ≤ 54.2 := by norm_num
    have step4 : (2.83 * 6.380512 * 2.999 : ℝ) * (1 + τ) ^ 4 ≤ 54.2 * (1 + τ) ^ 4 :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    nlinarith only [hT4le5, step3, step4, step3, step4, hT4le5]
  have hA0 : (0 : ℝ) ≤ (1 + τ) ^ 5 := by positivity
  unfold Rcoef Rm
  linarith only [hT3le5, hP2, hP3, hP4, hP5, hP6, hA0, hP1, hP2, hP3, hP4, hP5, hP6, hA0]

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `½|Var Z − V_B| ≤ 0.0023ε²` (l. 648–650): `0 ≤ e^α − (1+y)^t ≤ e^α αy/2`,
`0 ≤ e^{−α′} − (1−y′)^t ≤ e^{−α′}α′y′/(2(1−y′))`, `α ≤ ξ`, `α′ ≤ (17/16)ξ`, `y ≤ κ/d`, `y′ ≤ 17κ/(16d)` -/
theorem varZ_VB (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    |∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t - VBf d (Rqc.PowerSums.κ d (stepC B) * t / d)|
      ≤ 0.0046 * Rqc.PowerSums.ε (stepC B) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hvarZ := Walk.varZ B hB htr t
  have hz2 := Fluct.zeta2_stepMat B (by omega) hB htr
  have hz11 := Fluct.zeta11_stepMat B (by omega) hB htr
  simp only [Walk.zeta2, Walk.zeta11, Setting.stepMat] at hvarZ hz2 hz11
  rw [hz2, hz11] at hvarZ
  push_cast at hvarZ hτd ⊢
  set D : ℝ := (k : ℝ) + 2 with hDdef
  set p2 : ℝ := Rqc.PowerSums.p (stepC B) 2 with hp2def
  set ε : ℝ := Rqc.PowerSums.ε (stepC B) with hεdef
  set τ : ℝ := Rqc.PowerSums.κ (k + 2) (stepC B) * t with hτdef
  set y : ℝ := p2 / (D * (D + 1)) with hydef
  set y' : ℝ := p2 / (D * (D - 1)) with hy'def
  set α : ℝ := τ * (D - 1) / D ^ 2 with hαdef
  set α' : ℝ := τ * (D + 1) / D ^ 2 with hα'def
  have hdR : (16 : ℝ) ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hD0 : (0 : ℝ) < D := by linarith only [hdR]
  have hDp1 : (0 : ℝ) < D + 1 := by linarith only [hdR]
  have hDm1 : (0 : ℝ) < D - 1 := by linarith only [hdR]
  have hp2_0 : 0 ≤ p2 := Rqc.PowerSums.p2_nonneg _
  have hp2le : p2 ≤ D * ε ^ 2 := by
    rw [hp2def, hεdef, hDdef]; exact_mod_cast Rqc.PowerSums.p2_le (stepC B)
  have hε0 : 0 ≤ ε := by rw [hεdef]; exact norm_nonneg _
  have hε2le : ε ^ 2 ≤ (1 / 33 : ℝ) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  -- `κ` in closed form, hence `τ` and the `t*y = α`, `t*y' = α'` identities
  have hκeq : Rqc.PowerSums.κ (k + 2) (stepC B) = D * p2 / (D ^ 2 - 1) := by
    unfold Rqc.PowerSums.κ
    push_cast
    rw [← hDdef, ← hp2def]
  have hDsq1 : (0 : ℝ) < D ^ 2 - 1 := by nlinarith only [hdR]
  have hτeq : τ = D * p2 * t / (D ^ 2 - 1) := by rw [hτdef, hκeq]; ring
  have hτ0 : 0 ≤ τ := by
    rw [hτeq]
    exact div_nonneg (mul_nonneg (mul_nonneg hD0.le hp2_0) (Nat.cast_nonneg t)) hDsq1.le
  have hty : (t : ℝ) * y = α := by
    rw [hydef, hαdef, hτeq]
    have h1 : D ≠ 0 := hD0.ne'
    have h2 : D + 1 ≠ 0 := hDp1.ne'
    have h3 : D - 1 ≠ 0 := hDm1.ne'
    have h4 : D ^ 2 - 1 ≠ 0 := hDsq1.ne'
    field_simp
    ring
  have hty' : (t : ℝ) * y' = α' := by
    rw [hy'def, hα'def, hτeq]
    have h1 : D ≠ 0 := hD0.ne'
    have h2 : D + 1 ≠ 0 := hDp1.ne'
    have h3 : D - 1 ≠ 0 := hDm1.ne'
    have h4 : D ^ 2 - 1 ≠ 0 := hDsq1.ne'
    field_simp
    ring
  -- bounds on `y`, `y'`
  have hy0 : 0 ≤ y := by
    rw [hydef]; exact div_nonneg hp2_0 (mul_nonneg hD0.le hDp1.le)
  have hy'0 : 0 ≤ y' := by
    rw [hy'def]; exact div_nonneg hp2_0 (mul_nonneg hD0.le hDm1.le)
  have hyle : y ≤ ε ^ 2 / 17 := by
    rw [hydef]
    calc p2 / (D * (D + 1)) ≤ D * ε ^ 2 / (D * (D + 1)) :=
          div_le_div_of_nonneg_right hp2le (mul_nonneg hD0.le hDp1.le)
      _ = ε ^ 2 / (D + 1) := mul_div_mul_left (ε ^ 2) (D + 1) hD0.ne'
      _ ≤ ε ^ 2 / 17 := div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) (by linarith only [hdR])
  have hy'le : y' ≤ ε ^ 2 / 15 := by
    rw [hy'def]
    calc p2 / (D * (D - 1)) ≤ D * ε ^ 2 / (D * (D - 1)) :=
          div_le_div_of_nonneg_right hp2le (mul_nonneg hD0.le hDm1.le)
      _ = ε ^ 2 / (D - 1) := mul_div_mul_left (ε ^ 2) (D - 1) hD0.ne'
      _ ≤ ε ^ 2 / 15 := div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) (by linarith only [hdR])
  have hyle1 : y ≤ 1 := by nlinarith only [hε2le, hyle, hyle, hε2le]
  have hy'lehalf : y' ≤ 1 / 2 := by nlinarith only [hε2le, hy'le, hy'le, hε2le]
  have hy'small : 1 + y' ≤ 1.001 := by nlinarith only [hε2le, hy'le, hy'le, hε2le]
  -- bounds on `α`, `α'`
  have hα0 : 0 ≤ α := by
    rw [hαdef]; exact div_nonneg (mul_nonneg hτ0 hDm1.le) (by positivity)
  have hα'0 : 0 ≤ α' := by
    rw [hα'def]; exact div_nonneg (mul_nonneg hτ0 hDp1.le) (by positivity)
  have hαle : α ≤ 1 / 8 := by
    rw [hαdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hτd, hdR, hDm1, mul_le_mul_of_nonneg_right hτd hDm1.le]
  have hα'le : α' ≤ 17 / 128 := by
    rw [hα'def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hτd, hdR, hD0, hDp1, mul_le_mul_of_nonneg_right hτd hDp1.le,
      mul_nonneg hD0.le (show (0 : ℝ) ≤ D - 16 by linarith)]
  have heA : exp α ≤ 1.1333 := (Real.exp_le_exp.2 hαle).trans FluctSimple.exp_eighth
  have heA' : exp (-α') ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hα'0])
  -- the `(1±y)^t` vs `e^{±ty}` comparisons
  have hΔ1 : |(1 + y) ^ t - exp α| ≤ exp α * y * α / 2 := by
    have hplus := Covariance.cc_pow_plus hy0 hyle1 t
    rw [hty] at hplus
    obtain ⟨hlo, hhi⟩ := hplus
    have h3 : (t : ℝ) * (y ^ 2 / 2) = α * y / 2 := by
      have e : (t : ℝ) * (y ^ 2 / 2) = (t : ℝ) * y * y / 2 := by ring
      rw [e, hty]
    rw [h3] at hlo
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hhi, hhi])]
    nlinarith only [hlo, hlo]
  have hΔ2 : |(1 - y') ^ t - exp (-α')| ≤ exp (-α') * y' * (1 + y') * α' / 2 := by
    have hminus := Covariance.cc_pow_minus hy'0 hy'lehalf t
    rw [hty'] at hminus
    obtain ⟨hlo, hhi⟩ := hminus
    have h3 : (t : ℝ) * (y' ^ 2 * (1 + y') / 2) = α' * y' * (1 + y') / 2 := by
      have e : (t : ℝ) * (y' ^ 2 * (1 + y') / 2) = (t : ℝ) * y' * y' * (1 + y') / 2 := by ring
      rw [e, hty']
    rw [h3] at hlo
    rw [abs_of_nonpos (by linarith only [hhi, hhi])]
    nlinarith only [hlo, hlo]
  -- `Var Z − V_B` in terms of `Δ1`, `Δ2`
  have hkey : (∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t) - VBf D (τ / D)
      = (D + 1) / (2 * D) * ((1 + y) ^ t - exp α)
        + (D - 1) / (2 * D) * ((1 - y') ^ t - exp (-α')) := by
    rw [hvarZ]
    unfold VBf
    have hxD : τ / D * (D - 1) / D = α := by rw [hαdef]; field_simp
    have hxD' : -(τ / D * (D + 1) / D) = -α' := by rw [hα'def]; field_simp
    rw [hxD, hxD']
    ring
  rw [hkey]
  have hc1le : (D + 1) / (2 * D) ≤ 17 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hdR]
  have hc2le : (D - 1) / (2 * D) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only []
  have hc1_0 : (0 : ℝ) ≤ (D + 1) / (2 * D) := by positivity
  have hc2_0 : (0 : ℝ) ≤ (D - 1) / (2 * D) := div_nonneg hDm1.le (by positivity)
  have hexpA0 : (0 : ℝ) ≤ exp α := (exp_pos _).le
  have hexpA'0 : (0 : ℝ) ≤ exp (-α') := (exp_pos _).le
  have hy'p1_0 : (0 : ℝ) ≤ 1 + y' := by linarith only [hy'0]
  have hT1 : (D + 1) / (2 * D) * (exp α * y * α / 2) ≤ 0.00222 * ε ^ 2 := by
    have m1 : exp α * y ≤ 1.1333 * (ε ^ 2 / 17) := mul_le_mul heA hyle hy0 (by norm_num)
    have m2 : exp α * y * α ≤ 1.1333 * (ε ^ 2 / 17) * (1 / 8) :=
      mul_le_mul m1 hαle hα0 (by positivity)
    have hnn : (0 : ℝ) ≤ exp α * y * α / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hexpA0 hy0) hα0) (by norm_num)
    have m3 : (D + 1) / (2 * D) * (exp α * y * α / 2)
        ≤ 17 / 32 * (1.1333 * (ε ^ 2 / 17) * (1 / 8) / 2) :=
      mul_le_mul hc1le (by linarith only [m2, m2]) hnn (by norm_num)
    nlinarith only [m3, m3, sq_nonneg ε]
  have hT2 : (D - 1) / (2 * D) * (exp (-α') * y' * (1 + y') * α' / 2) ≤ 0.00222 * ε ^ 2 := by
    have m1 : exp (-α') * y' ≤ 1 * (ε ^ 2 / 15) := mul_le_mul heA' hy'le hy'0 (by norm_num)
    have m2 : exp (-α') * y' * (1 + y') ≤ 1 * (ε ^ 2 / 15) * 1.001 :=
      mul_le_mul m1 hy'small hy'p1_0 (by positivity)
    have m3 : exp (-α') * y' * (1 + y') * α' ≤ 1 * (ε ^ 2 / 15) * 1.001 * (17 / 128) :=
      mul_le_mul m2 hα'le hα'0 (by positivity)
    have hnn : (0 : ℝ) ≤ exp (-α') * y' * (1 + y') * α' / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hexpA'0 hy'0) hy'p1_0) hα'0) (by norm_num)
    have m4 : (D - 1) / (2 * D) * (exp (-α') * y' * (1 + y') * α' / 2)
        ≤ 1 / 2 * (1 * (ε ^ 2 / 15) * 1.001 * (17 / 128) / 2) :=
      mul_le_mul hc2le (by linarith only [m3, m3]) hnn (by norm_num)
    nlinarith only [m4, m4, sq_nonneg ε]
  have htri := abs_add_le ((D + 1) / (2 * D) * ((1 + y) ^ t - exp α))
    ((D - 1) / (2 * D) * ((1 - y') ^ t - exp (-α')))
  have hb1 : |(D + 1) / (2 * D) * ((1 + y) ^ t - exp α)| ≤ (D + 1) / (2 * D) * (exp α * y * α / 2) := by
    rw [abs_mul, abs_of_nonneg hc1_0]
    exact mul_le_mul_of_nonneg_left hΔ1 hc1_0
  have hb2 : |(D - 1) / (2 * D) * ((1 - y') ^ t - exp (-α'))|
      ≤ (D - 1) / (2 * D) * (exp (-α') * y' * (1 + y') * α' / 2) := by
    rw [abs_mul, abs_of_nonneg hc2_0]
    exact mul_le_mul_of_nonneg_left hΔ2 hc2_0
  calc |(D + 1) / (2 * D) * ((1 + y) ^ t - exp α) + (D - 1) / (2 * D) * ((1 - y') ^ t - exp (-α'))|
      ≤ |(D + 1) / (2 * D) * ((1 + y) ^ t - exp α)|
        + |(D - 1) / (2 * D) * ((1 - y') ^ t - exp (-α'))| := htri
    _ ≤ (D + 1) / (2 * D) * (exp α * y * α / 2) + (D - 1) / (2 * D) * (exp (-α') * y' * (1 + y') * α' / 2) :=
        add_le_add hb1 hb2
    _ ≤ 0.0046 * ε ^ 2 := by linarith only [hy0, hyle, hT1, hT2, hT1, hT2]

end Coefficient
