import EntropyRates.FirstOrderTerm.Defs

/-!
# The Brownian bracket `γ^B` of the covariance

`gammaB_bound`: `|γ_m^B| ≤ 1/(m(m−2)) + τ/d²` for `m ≥ 3`, `τ ≥ 0` (`γ_m^B = ρ₁(m)θ_B − 1`, `1 − τ/d² ≤ θ_B ≤ 1`).
-/

open Real

noncomputable section

namespace FirstOrderTerm

variable (d : ℕ) (τ : ℝ)

variable (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8)
include hd hτ hτd

omit hd hτd in
/-- `θ_B ≤ 1` for `τ ≥ 0`. -/
private lemma thetaB_le_one : Covariance.thetaB d τ ≤ 1 := by
  unfold Covariance.thetaB
  rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
  apply Real.exp_le_exp.mpr
  have heq : -τ / (d:ℝ) ^ 2 = -(τ / (d:ℝ) ^ 2) := by ring
  rw [heq]
  have : (0:ℝ) ≤ τ / (d:ℝ) ^ 2 := by positivity
  linarith

omit hd hτ hτd in
/-- `θ_B > 0`. -/
private lemma thetaB_pos : 0 < Covariance.thetaB d τ := by unfold Covariance.thetaB; exact Real.exp_pos _

omit hd hτ hτd in
/-- `1 - τ/d² ≤ θ_B`. -/
private lemma thetaB_ge : 1 - τ / (d:ℝ) ^ 2 ≤ Covariance.thetaB d τ := by
  unfold Covariance.thetaB
  have heq : -τ / (d:ℝ) ^ 2 = -(τ / (d:ℝ) ^ 2) := by ring
  rw [heq]
  have h := Real.add_one_le_exp (-(τ / (d:ℝ) ^ 2))
  linarith

omit hd hτd in
/-- `|γ_m^B| ≤ 1/(m(m−2)) + τ/d²` (`m ≥ 3`) -/
theorem gammaB_bound (m : ℕ) (hm : 3 ≤ m) :
    |gammaB d τ m| ≤ 1 / ((m : ℝ) * ((m : ℝ) - 2)) + τ / (d : ℝ) ^ 2 := by
  have hm3 : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm2pos : (0:ℝ) < (m:ℝ) - 2 := by linarith only [hm3]
  have hrho1 : rho1 m = 1 + 1 / ((m:ℝ) * ((m:ℝ) - 2)) := by
    unfold rho1; field_simp; ring
  have hle1 := thetaB_le_one d τ hτ
  have hge := thetaB_ge d τ
  have hpos := thetaB_pos d τ
  have hem0 : 0 ≤ 1 / ((m:ℝ) * ((m:ℝ) - 2)) := by positivity
  unfold gammaB
  rw [hrho1, abs_le]
  constructor
  · nlinarith only [hge, hpos, hem0, mul_nonneg hem0 hpos.le]
  · nlinarith only [hle1, hge, hem0, mul_le_mul_of_nonneg_left hle1 hem0]

end FirstOrderTerm
