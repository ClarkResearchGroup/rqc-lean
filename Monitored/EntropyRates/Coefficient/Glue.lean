import EntropyRates.Coefficient.BrownianComparison
import RqcLean.Spectral.Master
import EntropyRates.Coefficient.BrownianExpansions
import EntropyRates.Coefficient.Decomposition
import EntropyRates.Covariance.KBound
import RqcLean.Spectral.PowerSums

/-!
# The variance of `Z` against its Brownian value, and the coefficient `g(τ)`

* `varZ_VB`: `|Var Z − V_B| ≤ 0.6ε²τ/d²` (`Var Z = ((d+1)/(2d))(1+y)^t + ((d−1)/(2d))(1−y′)^t − 1`,
  `Covariance.cc_pow_plus`, `Covariance.cc_pow_minus`);
* `g_eq`, `ffun_eq`: `g = f − δD`, `f = c − τ²/4 − (τ²/2)D` (eq. (g); `τ ≠ 0`).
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

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `|Var Z − V_B| ≤ 0.6ε²τ/d²`: `0 ≤ e^α − (1+y)^t ≤ e^α αy/2`,
`0 ≤ e^{−α′} − (1−y′)^t ≤ e^{−α′}α′y′/(2(1−y′))`, `α ≤ τ/d`, `α′ ≤ (17/16)τ/d`,
`y ≤ ε²/(d+1)`, `y′ ≤ ε²/(d−1)` -/
theorem varZ_VB (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    |∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t - VBf d (Rqc.PowerSums.κ d (stepC B) * t / d)|
      ≤ 0.6 * Rqc.PowerSums.ε (stepC B) ^ 2 * (Rqc.PowerSums.κ d (stepC B) * t) / (d : ℝ) ^ 2 := by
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
    field_simp
    ring
  have hty' : (t : ℝ) * y' = α' := by
    rw [hy'def, hα'def, hτeq]
    field_simp
    ring
  -- bounds on `y`, `y'`
  have hy0 : 0 ≤ y := by
    rw [hydef]; exact div_nonneg hp2_0 (mul_nonneg hD0.le hDp1.le)
  have hy'0 : 0 ≤ y' := by
    rw [hy'def]; exact div_nonneg hp2_0 (mul_nonneg hD0.le hDm1.le)
  have hyD : y * (D + 1) ≤ ε ^ 2 := by
    rw [hydef, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hD0 hDp1)]
    nlinarith only [mul_le_mul_of_nonneg_right hp2le hDp1.le]
  have hy'D : y' * (D - 1) ≤ ε ^ 2 := by
    rw [hy'def, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hD0 hDm1)]
    nlinarith only [mul_le_mul_of_nonneg_right hp2le hDm1.le]
  have hyle1 : y ≤ 1 := by nlinarith only [hε2le, hyD, hdR, hy0]
  have hy'le : y' ≤ 0.001 := by nlinarith only [hε2le, hy'D, hdR, hy'0]
  have hy'lehalf : y' ≤ 1 / 2 := by linarith only [hy'le]
  -- bounds on `α`, `α'`
  have hα0 : 0 ≤ α := by
    rw [hαdef]; exact div_nonneg (mul_nonneg hτ0 hDm1.le) (by positivity)
  have hα'0 : 0 ≤ α' := by
    rw [hα'def]; exact div_nonneg (mul_nonneg hτ0 hDp1.le) (by positivity)
  have hαle : α ≤ 1 / 8 := by
    rw [hαdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hτd, hdR, hDm1, mul_le_mul_of_nonneg_right hτd hDm1.le]
  have hατ : α ≤ τ / D := by
    rw [hαdef, div_le_div_iff₀ (by positivity) hD0]
    nlinarith only [mul_nonneg hτ0 hD0.le]
  have hα'τ : α' ≤ 17 / 16 * (τ / D) := by
    rw [hα'def, div_le_iff₀ (by positivity)]
    have e : 17 / 16 * (τ / D) * D ^ 2 = 17 / 16 * (τ * D) := by field_simp
    rw [e]
    nlinarith only [mul_nonneg hτ0 (show (0 : ℝ) ≤ D - 16 by linarith only [hdR])]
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
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hhi])]
    nlinarith only [hlo]
  have hΔ2 : |(1 - y') ^ t - exp (-α')| ≤ exp (-α') * y' * (1 + y') * α' / 2 := by
    have hminus := Covariance.cc_pow_minus hy'0 hy'lehalf t
    rw [hty'] at hminus
    obtain ⟨hlo, hhi⟩ := hminus
    have h3 : (t : ℝ) * (y' ^ 2 * (1 + y') / 2) = α' * y' * (1 + y') / 2 := by
      have e : (t : ℝ) * (y' ^ 2 * (1 + y') / 2) = (t : ℝ) * y' * y' * (1 + y') / 2 := by ring
      rw [e, hty']
    rw [h3] at hlo
    rw [abs_of_nonpos (by linarith only [hhi])]
    nlinarith only [hlo]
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
  have hc1_0 : (0 : ℝ) ≤ (D + 1) / (2 * D) := by positivity
  have hc2_0 : (0 : ℝ) ≤ (D - 1) / (2 * D) := div_nonneg hDm1.le (by positivity)
  have hx0 : 0 ≤ τ / D := div_nonneg hτ0 hD0.le
  have hT1 : (D + 1) / (2 * D) * (exp α * y * α / 2) ≤ 0.3 * (ε ^ 2 * (τ / D) / D) := by
    have m1 : exp α * (y * (D + 1)) * α ≤ 1.1333 * ε ^ 2 * (τ / D) :=
      mul_le_mul (mul_le_mul heA hyD (by positivity) (by norm_num)) hατ hα0 (by positivity)
    have m2 := div_le_div_of_nonneg_right m1 hD0.le
    have e1 : (D + 1) / (2 * D) * (exp α * y * α / 2) = exp α * (y * (D + 1)) * α / D / 4 := by
      field_simp; ring
    have e2 : 1.1333 * ε ^ 2 * (τ / D) / D = 1.1333 * (ε ^ 2 * (τ / D) / D) := by ring
    have hnn : 0 ≤ ε ^ 2 * (τ / D) / D := by positivity
    rw [e1]; rw [e2] at m2
    linarith only [m2, hnn]
  have hT2 : (D - 1) / (2 * D) * (exp (-α') * y' * (1 + y') * α' / 2) ≤ 0.3 * (ε ^ 2 * (τ / D) / D) := by
    have hyD0 : 0 ≤ y' * (D - 1) := mul_nonneg hy'0 hDm1.le
    have m1 : exp (-α') * (y' * (D - 1)) * (1 + y') * α' ≤ 1 * ε ^ 2 * 1.001 * (17 / 16 * (τ / D)) :=
      mul_le_mul (mul_le_mul (mul_le_mul heA' hy'D hyD0 (by norm_num)) (by linarith only [hy'le])
        (by linarith only [hy'0]) (by positivity)) hα'τ hα'0 (by positivity)
    have m2 := div_le_div_of_nonneg_right m1 hD0.le
    have e1 : (D - 1) / (2 * D) * (exp (-α') * y' * (1 + y') * α' / 2)
        = exp (-α') * (y' * (D - 1)) * (1 + y') * α' / D / 4 := by
      field_simp; ring
    have e2 : 1 * ε ^ 2 * 1.001 * (17 / 16 * (τ / D)) / D = 1.0635625 * (ε ^ 2 * (τ / D) / D) := by ring
    have hnn : 0 ≤ ε ^ 2 * (τ / D) / D := by positivity
    rw [e1]; rw [e2] at m2
    linarith only [m2, hnn]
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
    _ ≤ 0.6 * ε ^ 2 * τ / D ^ 2 := by
        have e : 0.6 * ε ^ 2 * τ / D ^ 2 = 0.6 * (ε ^ 2 * (τ / D) / D) := by field_simp
        rw [e]; linarith only [hT1, hT2]

end Coefficient
