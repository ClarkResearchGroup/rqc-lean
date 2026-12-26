import EntropyRates.AllTau.Main
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The second-order mean with a remainder of order `(1+τ)⁵/d³`

`Main.main_eps4` (`EntropyRates/AllTau/Main.lean`) has the remainder `R₄(τ)/d³ + O((1+log d)²/d⁴)`, `R₄ = O((1+τ)³ log τ)`.
This file derives from it the older form with a single remainder `R′(τ)/d³`, `R′ ≤ 490(1+τ)⁵`, which is the statement
of Theorem 3'.

* `Rm`, `Rcoef`, `Rprime`: the definitions of the remainder (`rfl`-equal to those of `Misc/ExactEntropy/Statement.lean`);
* `R4_le_Rcoef`: `R₄(τ) + K(τ)/16 ≤ R(τ)`; `log_sq_bound`: `(1 + log d)² ≤ 0.89 d` for `d ≥ 16`;
* `eps4_rhs_le`: the right-hand side of `Main.main_eps4` and `Main.main_eps4_phi` is at most `15.4ε² + R′(τ)/d³`;
* `Rcoef_le`, `Rprime_le`: the envelopes `380(1+τ)⁵`, `490(1+τ)⁵`; `Covariance.K_le_rate`, `Coefficient.EDEM_bound`;
* **`Main.main_eps2`**, `Main.main_eps2_envelope`, `Main.fluct_eps2`.
-/

open MeasureTheory Real Setting

noncomputable section

namespace Covariance

/-- the Poisson-tail remainder `1 - e^{-s}(1+s+s²/2+s³/6)`, used for `K_le_rate`. -/
private def rate_Q (s : ℝ) : ℝ := 1 - Real.exp (-s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6)

private theorem hasDerivAt_rate_Q (s : ℝ) : HasDerivAt rate_Q (Real.exp (-s) * s ^ 3 / 6) s := by
  unfold rate_Q
  have hP : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6) (1 + s + s ^ 2 / 2) s := by
    have := (((hasDerivAt_id s).const_add 1).add ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 3 s).div_const 6)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine (((EulerMaclaurin.hasDerivAt_expneg s).mul hP).const_sub 1).congr_deriv ?_
  ring

private theorem rate_Q_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rate_Q s :=
  Rqc.nonneg_of_deriv_nonneg hasDerivAt_rate_Q (by simp [rate_Q])
    (fun x _ => by positivity) hs

private theorem rate_Q_le {s : ℝ} (hs : 0 ≤ s) : rate_Q s ≤ s ^ 4 / 24 := by
  have h : ∀ x, HasDerivAt (fun s : ℝ => s ^ 4 / 24 - rate_Q s)
      (x ^ 3 / 6 * (1 - Real.exp (-x))) x := fun x => by
    refine (((hasDerivAt_pow 4 x).div_const 24).sub (hasDerivAt_rate_Q x)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have := Rqc.nonneg_of_deriv_nonneg h (by simp [rate_Q]) (fun x hx => by
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 0 ≤ x ^ 3 / 6 := by positivity
    nlinarith) hs
  linarith

/-- `K(τ) ≤ τ⁴(1.84 + 0.2τ)/720` for `τ ≥ 0`: `6 - e^{-τ}(6+6τ+3τ²+τ³) = 6 rate_Q(τ) ∈ [0, τ⁴/4]`
(`6 · Pr[Poisson(τ) ≥ 4]`), so `|6-τ⁴/4-e^{-τ}(...)| ≤ τ⁴/4`, and `(1-e^{-τ})τ³ ≤ τ⁴`. -/
theorem K_le_rate (τ : ℝ) (hτ : 0 ≤ τ) : EulerMaclaurin.K τ ≤ τ ^ 4 * (1.84 + 0.2 * τ) / 720 := by
  unfold EulerMaclaurin.K
  have hQ0 : 0 ≤ rate_Q τ := rate_Q_nonneg hτ
  have hQle : rate_Q τ ≤ τ ^ 4 / 24 := rate_Q_le hτ
  have hfeq : 6 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3) = 6 * rate_Q τ := by
    unfold rate_Q; ring
  have habs : |6 - τ ^ 4 / 4 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| ≤ τ ^ 4 / 4 := by
    rw [abs_le]; constructor <;> linarith
  have h1e : 1 - Real.exp (-τ) ≤ τ := by
    have := Real.add_one_le_exp (-τ); linarith
  have hτ3 : 0 ≤ τ ^ 3 := by positivity
  have hlastterm : 4 / 3 * (1 - Real.exp (-τ)) * τ ^ 3 ≤ 4 / 3 * τ * τ ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hτ3
  have hfin : |6 - τ ^ 4 / 4 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| + τ ^ 5 / 5
        + 4 / 3 * (1 - Real.exp (-τ)) * τ ^ 3
      ≤ τ ^ 4 * (1.84 + 0.2 * τ) := by
    nlinarith [habs, hlastterm, pow_nonneg hτ 4]
  have hstep := mul_le_mul_of_nonneg_left hfin (by norm_num : (0:ℝ) ≤ 1 / 720)
  have heq : (1:ℝ) / 720 * (τ ^ 4 * (1.84 + 0.2 * τ)) = τ ^ 4 * (1.84 + 0.2 * τ) / 720 := by ring
  linarith [hstep, heq]

end Covariance

namespace Coefficient

/-- Prop. 2.3: `R_m(τ) = 1.06 τ s_τ √M_τ + (17.5 + 8.7τ) s_τ² M_τ + 2.83 s_τ^{3/2} M_τ`
(`s^{3/2}` written `s √s`) -/
def Rm (τ : ℝ) : ℝ :=
  1.06 * τ * sT τ * √(MT τ) + (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ + 2.83 * (sT τ * √(sT τ)) * MT τ

/-- Theorem 1: `R(τ) = 0.084(1+τ)³ + [(0.635ℓ_τ + 3.840)(1+τ)³ + τ³] + K(τ)/16 + R_m(τ)` -/
def Rcoef (τ : ℝ) : ℝ :=
  0.084 * (1 + τ) ^ 3 + ((0.635 * ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3) + EulerMaclaurin.K τ / 16
    + Rm τ

/-- the error of `EDEM` against its limit in the form `K(τ)/(16d³)`, `d ≥ 16` -/
theorem EDEM_bound (d : ℕ) (hd : 16 ≤ d) (τ : ℝ) (hτ : 0 < τ) :
    |EulerMaclaurin.EDEM τ d - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2|
      ≤ EulerMaclaurin.K τ / (16 * (d : ℝ) ^ 3) := by
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have h := EulerMaclaurin.EDbound τ hτ d (by omega)
  have hK0 : 0 ≤ EulerMaclaurin.K τ := by
    unfold EulerMaclaurin.K
    have : 0 ≤ 1 - exp (-τ) := by linarith [exp_le_one_iff.2 (by linarith : -τ ≤ 0)]
    positivity
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (16 : ℝ) * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_right hdR (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3); nlinarith
  exact mul_le_mul_of_nonneg_left this hK0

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
  have hSTle : √τ ≤ (1 + τ) / 2 := by nlinarith only [hS2, sq_nonneg (√τ - 1), hS0]
  -- `s_τ ≤ 3.44(1+τ)`, `s_τ² ≤ 11.92τ(1+τ)`
  have hsT_le : sT τ ≤ 3.44 * (1 + τ) := by unfold sT; nlinarith only [hτ, hSTle, hS0]
  have hτS : τ * √τ ≤ τ * ((1 + τ) / 2) := mul_le_mul_of_nonneg_left hSTle hτ
  have hsT2_le : sT τ ^ 2 ≤ 11.92 * τ * (1 + τ) := by
    unfold sT
    have hexpand : (3.25 * τ + 0.373 * √τ) ^ 2
        = 10.5625 * τ ^ 2 + 2.4245 * (τ * √τ) + 0.139129 * √τ ^ 2 := by ring
    rw [hexpand, hS2]
    nlinarith only [hτ, hτS]
  -- `M_τ ≤ 2.999(1+τ)²`, `√M_τ ≤ 1.7321(1+τ)`
  have hexp34 : exp (3 / 4 : ℝ) ≤ 2.1171 := FluctSimple.exp_three_quarters
  have hMT0 : 0 ≤ MT τ := by unfold MT; positivity
  have hMT_le : MT τ ≤ 2.999 * (1 + τ) ^ 2 := by
    unfold MT
    have h1 : (0 : ℝ) ≤ 1 + 1.19 * τ := by linarith only [hτ]
    have h2 : (1 + 1.19 * τ) ^ 2 ≤ (1.19 * (1 + τ)) ^ 2 :=
      pow_le_pow_left₀ h1 (by linarith only []) 2
    calc exp (3 / 4 : ℝ) * (1 + 1.19 * τ) ^ 2
        ≤ 2.1171 * (1 + 1.19 * τ) ^ 2 := mul_le_mul_of_nonneg_right hexp34 (by positivity)
      _ ≤ 2.1171 * (1.19 * (1 + τ)) ^ 2 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 2.999 * (1 + τ) ^ 2 := by nlinarith only [hτ, hsT2_le, sq_nonneg (1 + τ)]
  have hsqrtMT_le : √(MT τ) ≤ 1.7321 * (1 + τ) := by
    have hbound : MT τ ≤ (1.7321 * (1 + τ)) ^ 2 := by nlinarith only [hτ, hsT2_le, hMT_le, sq_nonneg (1 + τ)]
    have h2 := Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.7321 * (1 + τ))] at h2
  -- `√(s_τ) ≤ 1.8548(1+τ)`
  have hsT_le2 : sT τ ≤ 3.44 * (1 + τ) ^ 2 := by nlinarith only [hsT_le, hsT2_le, hT1]
  have hsqrtsT_le : √(sT τ) ≤ 1.8548 * (1 + τ) := by
    have hbound : sT τ ≤ (1.8548 * (1 + τ)) ^ 2 := by nlinarith only [hτ, hsT_le, hsT2_le, hsT_le2, sq_nonneg (1 + τ)]
    have h2 := Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1.8548 * (1 + τ))] at h2
  -- Term 1: `0.084(1+τ)³ ≤ 0.084(1+τ)⁵`
  have hP1 : 0.084 * (1 + τ) ^ 3 ≤ 0.084 * (1 + τ) ^ 5 := by nlinarith only [hT3le5]
  -- Term 2: `(0.635 ℓ_τ + 3.840)(1+τ)³ + τ³ ≤ 6.2(1+τ)⁵`
  have hellT_le : ellT τ ≤ 1.134 + τ := by unfold ellT; linarith only [hlog]
  have hP2 : (0.635 * ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3 ≤ 6.2 * (1 + τ) ^ 5 := by
    have hc : 0.635 * ellT τ + 3.840 ≤ 4.56009 + 0.635 * τ := by nlinarith only [hellT_le]
    have step1 : (0.635 * ellT τ + 3.840) * (1 + τ) ^ 3
        ≤ (4.56009 + 0.635 * τ) * (1 + τ) ^ 3 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have step2 : (4.56009 + 0.635 * τ) * (1 + τ) ^ 3
        ≤ 4.56009 * (1 + τ) ^ 3 + 0.635 * (1 + τ) ^ 4 := by
      have : 0.635 * τ * (1 + τ) ^ 3 ≤ 0.635 * (1 + τ) ^ 4 := by
        have h4 : τ * (1 + τ) ^ 3 ≤ (1 + τ) * (1 + τ) ^ 3 :=
          mul_le_mul_of_nonneg_right hτT (by positivity)
        nlinarith only [h4]
      nlinarith only [this]
    have step3 : 4.56009 * (1 + τ) ^ 3 + 0.635 * (1 + τ) ^ 4 ≤ 5.196 * (1 + τ) ^ 5 := by
      nlinarith only [hT3le5, hT4le5, step2]
    linarith only [hT3le5, hT4le5, hτ3le5, step1, step2, step3]
  -- Term 3: `K(τ)/16 ≤ 0.001(1+τ)⁵`
  have hK := Covariance.K_le_rate τ hτ
  have hP3 : EulerMaclaurin.K τ / 16 ≤ 0.001 * (1 + τ) ^ 5 := by
    have hτ4 : τ ^ 4 ≤ (1 + τ) ^ 4 := pow_le_pow_left₀ hτ hτT 4
    have hfac : (1.84 + 0.2 * τ) ≤ 2.04 * (1 + τ) := by linarith only [hτ]
    have hfacnn : (0 : ℝ) ≤ 1.84 + 0.2 * τ := by linarith only [hτ]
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
      nlinarith only [hT3le5]
    nlinarith only [hτ, hT3le5, hT4le5, hsT2_le, step2, step3, step4]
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
      nlinarith only [this]
    have step1nn : (0 : ℝ) ≤ (17.5 + 8.7 * τ) * sT τ ^ 2 := by positivity
    have step3 : (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ ≤ 103.8232 * (1 + τ) ^ 3 * (2.999 * (1 + τ) ^ 2) :=
      mul_le_mul (step1.trans step2) hMT_le hMT0 (by positivity)
    have heq2 : (103.8232 : ℝ) * (1 + τ) ^ 3 * (2.999 * (1 + τ) ^ 2) = 311.3657768 * (1 + τ) ^ 5 := by
      ring
    linarith only [hT3le5, step1, step2, step1nn, step3, heq2]
  -- Term 6: `2.83 s_τ^{3/2} M_τ ≤ 54.2(1+τ)⁵`
  have hP6 : 2.83 * (sT τ * √(sT τ)) * MT τ ≤ 54.2 * (1 + τ) ^ 5 := by
    have step1 : sT τ * √(sT τ) ≤ 3.44 * (1 + τ) * (1.8548 * (1 + τ)) :=
      mul_le_mul hsT_le hsqrtsT_le (Real.sqrt_nonneg _) (by positivity)
    have heq1 : (3.44 : ℝ) * (1 + τ) * (1.8548 * (1 + τ)) = 6.380512 * (1 + τ) ^ 2 := by ring
    rw [heq1] at step1
    have step2 : 2.83 * (sT τ * √(sT τ)) ≤ 2.83 * (6.380512 * (1 + τ) ^ 2) :=
      mul_le_mul_of_nonneg_left step1 (by norm_num)
    have step3 : 2.83 * (sT τ * √(sT τ)) * MT τ
        ≤ 2.83 * (6.380512 * (1 + τ) ^ 2) * (2.999 * (1 + τ) ^ 2) :=
      mul_le_mul step2 hMT_le hMT0 (by positivity)
    have heq2 : (2.83 : ℝ) * (6.380512 * (1 + τ) ^ 2) * (2.999 * (1 + τ) ^ 2)
        = (2.83 * 6.380512 * 2.999) * (1 + τ) ^ 4 := by ring
    rw [heq2] at step3
    have hnum : (2.83 : ℝ) * 6.380512 * 2.999 ≤ 54.2 := by norm_num
    have step4 : (2.83 * 6.380512 * 2.999 : ℝ) * (1 + τ) ^ 4 ≤ 54.2 * (1 + τ) ^ 4 :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    nlinarith only [hT4le5, step3, step4]
  have hA0 : (0 : ℝ) ≤ (1 + τ) ^ 5 := by positivity
  unfold Rcoef Rm
  linarith only [hT3le5, hP2, hP3, hP4, hP5, hP6, hA0, hP1]

/-- `R₄ + K/16 ≤ R`: with `x = s_τ√M_τ`, `17.7 y√(τ(1+τ)) ≤ 17.5x² + 2.2 τ(1+τ)` -/
theorem R4_le_Rcoef (τ : ℝ) (hτ : 0 ≤ τ) : AllTau.R4 τ + EulerMaclaurin.K τ / 16 ≤ Rcoef τ := by
  have hT : (0 : ℝ) < 1 + τ := by linarith only [hτ]
  have hs0 : 0 ≤ sT τ := by unfold sT; positivity
  have hw0 : (0 : ℝ) ≤ 1 + 1.19 * τ := by positivity
  have he : 1.45 ≤ exp (3 / 8 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (3 / 8 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have hM : MT τ = (exp (3 / 8) * (1 + 1.19 * τ)) ^ 2 := by
    unfold MT
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
  have hMs : √(MT τ) = exp (3 / 8) * (1 + 1.19 * τ) := by rw [hM, Real.sqrt_sq (by positivity)]
  set y := AllTau.yT τ with hy
  have hy0 : 0 ≤ y := by rw [hy]; unfold AllTau.yT; positivity
  have hy1 : sT τ * √(MT τ) = exp (3 / 8) * y := by rw [hMs, hy]; unfold AllTau.yT; ring
  have hy2 : sT τ ^ 2 * MT τ = (exp (3 / 8) * y) ^ 2 := by rw [← hy1, mul_pow, Real.sq_sqrt (by rw [hM]; positivity)]
  have hx1 : 1.45 * y ≤ exp (3 / 8) * y := mul_le_mul_of_nonneg_right he hy0
  have hx2 : 2.1025 * y ^ 2 ≤ (exp (3 / 8) * y) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hx1 2
    linarith only [this, show (1.45 * y) ^ 2 = 2.1025 * y ^ 2 by ring]
  set r := √(τ * (1 + τ)) with hr
  have hr2 : r ^ 2 = τ * (1 + τ) := Real.sq_sqrt (by positivity)
  have hl0 : 0 ≤ log (1 + τ) := Real.log_nonneg (by linarith only [hτ])
  have hT3 : 0 ≤ (1 + τ) ^ 3 := by positivity
  have hτT : τ * (1 + τ) ≤ (1 + τ) ^ 3 / 4 := by nlinarith only [mul_nonneg hT.le (sq_nonneg (1 - τ))]
  have h1 : 17.7 * (y * r) ≤ 36.79375 * y ^ 2 + 2.2 * r ^ 2 := by
    nlinarith only [sq_nonneg (17.7 * r - 73.5875 * y), sq_nonneg r, sq_nonneg y]
  have h2 := mul_le_mul_of_nonneg_left hx1 hτ
  have h3 := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 17.5 + 8.7 * τ by positivity)
  have h4 : 0.13 * (τ * y) ≤ 18 * (τ * y ^ 2) + 0.001 * τ := by
    nlinarith only [mul_nonneg hτ (sq_nonneg (18 * y - 0.065)), hτ, mul_nonneg hτ (sq_nonneg y)]
  have h5 : τ ≤ (1 + τ) ^ 3 := by nlinarith only [hτ, pow_nonneg hτ 2, pow_nonneg hτ 3]
  have h6 : 0 ≤ 2.83 * (sT τ * √(sT τ)) * MT τ := by rw [hM]; positivity
  have h7 := mul_nonneg hl0 hT3
  have h8 : 0 ≤ τ ^ 3 := pow_nonneg hτ 3
  have e1 : 1.06 * τ * sT τ * √(MT τ) = 1.06 * (τ * (exp (3 / 8) * y)) := by rw [← hy1]; ring
  have e2 : (17.5 + 8.7 * τ) * sT τ ^ 2 * MT τ = (17.5 + 8.7 * τ) * (exp (3 / 8) * y) ^ 2 := by rw [← hy2]; ring
  unfold AllTau.R4 Rcoef Rm ellT
  rw [e1, e2, ← hy, ← hr]
  rw [hr2] at h1
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, hτT, hT3, mul_nonneg hτ hy0, mul_nonneg hτ (sq_nonneg y)]

end Coefficient

namespace FirstOrderTerm

/-- `R′(τ) = R(τ) + 0.445 P(τ)²` -/
def Rprime (τ : ℝ) : ℝ := Coefficient.Rcoef τ + 0.445 * Pt τ ^ 2

/-- `log 16 < 2.7725887232` (from `Real.log_two_lt_d9`, `log 16 = 4 log 2`). -/
private lemma log16_bound : Real.log 16 < 2.7725887232 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h16, Real.log_pow]
  push_cast
  linarith

/-- `(1+y/2)² ≤ eʸ` for `y ≥ 0` (from `Real.add_one_le_exp` at `y/2`, squared). -/
private lemma exp_quadratic_lb {y : ℝ} (hy0 : 0 ≤ y) : (1 + y / 2) ^ 2 ≤ Real.exp y := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
  have h0 : (0 : ℝ) ≤ 1 + y / 2 := by linarith
  have hsq : (1 + y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have heq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by rw [sq, ← Real.exp_add]; ring_nf
  linarith [hsq, heq]

/-- `(1 + log d)² ≤ 0.89 d` for `d ≥ 16` (used in `absorb`; `(1+log 16)²/16 = 0.88953…`).
Writing `d = 16 eʸ` (`y = log d - log 16 ≥ 0`) and using `eʸ ≥ (1+y/2)²`, this reduces to the
quadratic `14.24(1+y/2)² - (1+log16+y)² = (14.24 - c²) + (14.24-2c)y + 2.56y² ≥ 0` (`c = 1+log16`),
whose coefficients are all positive by `log16_bound`. -/
private lemma log_sq_bound (d : ℝ) (hd : 16 ≤ d) : (1 + Real.log d) ^ 2 ≤ 0.89 * d := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hL16 : Real.log 16 ≤ Real.log d := (Real.log_le_log_iff (by norm_num) hd0).mpr hd
  set y := Real.log d - Real.log 16 with hy_def
  have hy0 : 0 ≤ y := by linarith
  have hey : Real.exp y = d / 16 := by
    rw [hy_def, Real.exp_sub, Real.exp_log hd0, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
  have hexpy : (1 + y / 2) ^ 2 ≤ Real.exp y := exp_quadratic_lb hy0
  have hc : Real.log 16 < 2.7725887232 := log16_bound
  have hld : Real.log d = Real.log 16 + y := by rw [hy_def]; ring
  rw [hld]
  set c := Real.log 16 with hc_def
  have hcnn : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hstep : (1 + (c + y)) ^ 2 ≤ 14.24 * (1 + y / 2) ^ 2 := by
    nlinarith [hc, hcnn, hy0, sq_nonneg y, mul_nonneg hy0 hy0, mul_nonneg hcnn hy0]
  linarith

/-- the envelope `R′(τ) ≤ 490(1+τ)⁵` -/
theorem Rprime_le (τ : ℝ) (hτ : 0 ≤ τ) : Rprime τ ≤ 490 * (1 + τ) ^ 5 := by
  have hR := Coefficient.Rcoef_le τ hτ
  have hP0 : 0 ≤ Pt τ := by unfold Pt; positivity
  have hP : Pt τ ≤ 15.5 * (1 + τ) ^ 2 := by unfold Pt; nlinarith
  have hT : (1 : ℝ) ≤ 1 + τ := by linarith
  have h4 : (1 + τ) ^ 4 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT (by norm_num)
  unfold Rprime
  nlinarith

/-- the right-hand side of `Main.main_eps4` and `Main.main_eps4_phi` is at most `15.4ε² + R′(τ)/d³` -/
theorem eps4_rhs_le (d ε τ : ℝ) (hdR : 16 ≤ d) (hτ : 0 ≤ τ) :
    9.5 * ε ^ 2 + AllTau.R4 τ / d ^ 3 + (Pt τ ^ 2 * (1 + Real.log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / d ^ 4
      ≤ 15.4 * ε ^ 2 + Rprime τ / d ^ 3 := by
  have hd0 : 0 < d := by linarith only [hdR]
  have hR := Coefficient.R4_le_Rcoef τ hτ
  have hK := EulerMaclaurin.Ktilde_le_K τ hτ
  have hlog := mul_le_mul_of_nonneg_left (log_sq_bound d hdR) (sq_nonneg (Pt τ))
  have hK0 : 0 ≤ EulerMaclaurin.K τ := (EulerMaclaurin.Ktilde_nonneg τ hτ).trans hK
  have h1 : (Pt τ ^ 2 * (1 + Real.log d) ^ 2 / 2 + EulerMaclaurin.Ktilde τ) / d ^ 4
      ≤ (0.445 * Pt τ ^ 2 + EulerMaclaurin.K τ / 16) / d ^ 3 := by
    have e : (0.445 * Pt τ ^ 2 + EulerMaclaurin.K τ / 16) / d ^ 3
        = (0.445 * Pt τ ^ 2 + EulerMaclaurin.K τ / 16) * d / d ^ 4 := by field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith only [hlog, hK, mul_nonneg hK0 (sub_nonneg.2 hdR)]
  have h2 : AllTau.R4 τ / d ^ 3 + (0.445 * Pt τ ^ 2 + EulerMaclaurin.K τ / 16) / d ^ 3
      ≤ Rprime τ / d ^ 3 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold Rprime
    linarith only [hR]
  linarith only [h1, h2, sq_nonneg ε]

end FirstOrderTerm

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- **Theorem 1** of rate_note3: second order in `1/d` with an `O(ε²)` error and the exact first-order term -/
theorem main_eps2 (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have h := main_eps4 B hB htr hd hε hp2 t ht hτd
  simp only at h
  exact h.trans (FirstOrderTerm.eps4_rhs_le d ε τ hdR hτ)

/-- **Theorem 1** of rate_note3 with the envelope `R′(τ) ≤ 490(1+τ)⁵` -/
theorem main_eps2_envelope (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have h := main_eps2 B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hR := FirstOrderTerm.Rprime_le τ hτ0
  have := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)
  linarith

/-- **Corollary 1.2** of rate_note3: `|F − f(τ)/d²| ≤ 18.2ε² + (R′(τ) + K(τ)/16)/d³`, no `p₃`-term -/
theorem fluct_eps2 (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t))
        - Coefficient.ffun τ / (d : ℝ) ^ 2|
      ≤ 18.2 * ε ^ 2 + (FirstOrderTerm.Rprime τ + EulerMaclaurin.K τ / 16) / (d : ℝ) ^ 3 := by
  intro ε τ
  have h1 := main_eps2 B hB htr hd hε hp2 t ht hτd
  simp only at h1
  have hτ : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  have h2 := Coefficient.EDEM_bound d hd τ hτ
  have h3 := FirstOrderTerm.mean3 B hB htr hd hε hp2 t ht hτd
  have hqs : FirstOrderTerm.qs (stepC B) = Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2 := rfl
  rw [hqs] at h3
  have hg := Coefficient.g_eq τ
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t)
  set ED := ∫ U, Walk.Dhat B t U ∂(Walk.P t)
  set EM := EulerMaclaurin.EDEM τ d
  set Φ := FirstOrderTerm.Phi τ d
  set qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
  have key : ES - (log d - ED) - Coefficient.ffun τ / (d : ℝ) ^ 2
      = (ES - (log d - EulerMaclaurin.D τ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2))
        + (EM - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2) + (ED - EM - qs * Φ) := by
    rw [hg]; ring
  rw [key]
  have t3 := abs_add_le (ES - (log d - EulerMaclaurin.D τ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2)
    + (EM - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2)) (ED - EM - qs * Φ)
  have t2 := abs_add_le (ES - (log d - EulerMaclaurin.D τ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2))
    (EM - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2)
  have hsplit : (FirstOrderTerm.Rprime τ + EulerMaclaurin.K τ / 16) / (d : ℝ) ^ 3
      = FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3 + EulerMaclaurin.K τ / (16 * (d : ℝ) ^ 3) := by
    field_simp
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  linarith

end Main
