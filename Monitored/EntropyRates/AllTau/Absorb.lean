import EntropyRates.FirstOrderTerm.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rate note 4, §2/§5: the AM–GM absorption at order `d⁻⁴` (l. 165–167, 326, 334–337)

`absorb4`: for `q ≤ ε`, `τ ≥ 0`, `0 ≤ c ≤ τ(2.6 + τ/4)`, `d ≥ 16`,
`q(τ/d²·(2.93 + 2.36 log d + 0.51τ) + c/d²) ≤ ε²/2 + (P(τ)(1 + log d))²/(2d⁴)`
(`2.93 + 2.36L + 0.51τ + 2.6 + τ/4 ≤ (15.5 + 0.51τ)(1+L)` for `L ≥ 1/2`; then `qA ≤ εA ≤ ε²/2 + A²/2`).
`c = 0` gives Theorem 1; `c = τ(2.6 + τ/4)` (the gap between `φ_d` and `φ`, `Profiles.abs_Phi_add_phiC_le`) gives
Corollary 1.2.
-/

open Real

namespace AllTau

theorem absorb4 (d q ε τ c : ℝ) (hd : 16 ≤ d) (hq : q ≤ ε) (hτ : 0 ≤ τ) (hc : 0 ≤ c)
    (hc' : c ≤ τ * (2.6 + τ / 4)) :
    q * (τ / d ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ) + c / d ^ 2)
      ≤ ε ^ 2 / 2 + (FirstOrderTerm.Pt τ * (1 + Real.log d)) ^ 2 / (2 * d ^ 4) := by
  have hL : 1 / 2 ≤ Real.log d := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ d by linarith only [hd])
    linarith only [this, Real.log_two_gt_d9]
  set L := Real.log d with hLdef
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hd0 : 0 < d := by linarith only [hd]
  have hcond : τ * (2.93 + 2.36 * L + 0.51 * τ) + c ≤ FirstOrderTerm.Pt τ * (1 + L) := by
    have h1 : 2.93 + 2.36 * L + 0.51 * τ + (2.6 + τ / 4) ≤ (15.5 + 0.51 * τ) * (1 + L) := by
      nlinarith only [mul_nonneg hτ (sub_nonneg.2 hL), hL0, hτ]
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    unfold FirstOrderTerm.Pt
    linarith only [h2, hc']
  set A := τ / d ^ 2 * (2.93 + 2.36 * L + 0.51 * τ) + c / d ^ 2 with hAdef
  set M := FirstOrderTerm.Pt τ * (1 + L) / d ^ 2 with hMdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hAM : A ≤ M := by
    have e : A = (τ * (2.93 + 2.36 * L + 0.51 * τ) + c) / d ^ 2 := by rw [hAdef]; ring
    rw [e, hMdef]
    exact div_le_div_of_nonneg_right hcond (by positivity)
  have hA2M2 : A ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hA0 hAM 2
  have hqA : q * A ≤ ε * A := mul_le_mul_of_nonneg_right hq hA0
  have hAMGM : ε * A ≤ ε ^ 2 / 2 + A ^ 2 / 2 := by nlinarith only [sq_nonneg (ε - A)]
  have hfinal : (FirstOrderTerm.Pt τ * (1 + L)) ^ 2 / (2 * d ^ 4) = M ^ 2 / 2 := by
    rw [hMdef]; ring
  rw [hfinal]
  linarith only [hA2M2, hqA, hAMGM]

end AllTau
