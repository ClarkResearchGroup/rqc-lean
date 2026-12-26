import ExactEntropy.Variance.Pointwise
import ExactEntropy.ThetaFree.Assembly

/-!
# LogFree/Scalar: the constants of the log-free variance bound

All at `0 ≤ ε ≤ 1/33`, `d ≥ 16`: `beta2_le`, `cq_le`, `cq_ge`, `b1_le`, `b3_le`, `m3_poly_le` for the recursions of
`m̃₂` and `m̃₃` (`LogFree/StepM2`, `LogFree/StepM3`), and `kappa0_le` for `LogFree/VarianceBound`.
-/

open Real Finset

noncomputable section

namespace LogFree

/-! ## Constants (all at `0 ≤ ε ≤ 1/33`, `d ≥ 16`) -/

/-- `c_q = 3/(1-ε)² + 2ε/(1-ε)³` -/
def cq (ε : ℝ) : ℝ := 3 / (1 - ε) ^ 2 + 2 * ε / (1 - ε) ^ 3

/-- `b₁(ε,d) = 3(1 + 2ε/(1-ε)) + c_q (1 + 1/d)` -/
def b1fn (ε d : ℝ) : ℝ := 3 * (1 + 2 * ε / (1 - ε)) + cq ε * (1 + 1 / d)

/-- `b₃ = c_q / (2(1-ε)²)` -/
def b3fn (ε : ℝ) : ℝ := cq ε / (2 * (1 - ε) ^ 2)

/-- `(1 - ε)⁻¹ ≤ 33/32` for `ε ≤ 1/33` (`ThetaFree.inv_one_sub_le`, spelled with `⁻¹`). -/
theorem inv_one_sub_le (ε : ℝ) (hε : ε ≤ 1 / 33) : (1 - ε)⁻¹ ≤ 33 / 32 := by
  simpa only [one_div] using ThetaFree.inv_one_sub_le hε

theorem beta2_le (ε : ℝ) (hε : ε ≤ 1 / 33) : 4 * ε / (1 - ε) ≤ 1 / 8 := by
  have : 0 < 1 - ε := by linarith
  rw [div_le_iff₀ this]; linarith

theorem cq_eq (ε : ℝ) (hε : ε ≤ 1 / 33) :
    cq ε = 3 * ((1 - ε)⁻¹) ^ 2 + 2 * ε * ((1 - ε)⁻¹) ^ 3 := by
  have : 0 < 1 - ε := by linarith
  unfold cq; field_simp

theorem cq_le (ε : ℝ) (hε : ε ≤ 1 / 33) : cq ε ≤ 3.257 := by
  rw [cq_eq ε hε]
  have hu := inv_one_sub_le ε hε
  have hu0 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : ((1 - ε)⁻¹) ^ 2 ≤ (33 / 32) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have h3 : ((1 - ε)⁻¹) ^ 3 ≤ (33 / 32) ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have := mul_le_mul hε h3 (by positivity) (by norm_num : (0:ℝ) ≤ 1 / 33)
  norm_num at h2 h3 this ⊢
  linarith

theorem cq_ge (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) : 3 ≤ cq ε := by
  unfold cq
  have : 0 < 1 - ε := by linarith
  have : 3 ≤ 3 / (1 - ε) ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have : 0 ≤ 2 * ε / (1 - ε) ^ 3 := by positivity
  linarith

theorem b1_le (ε d : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hd : 16 ≤ d) : b1fn ε d ≤ 6.65 := by
  unfold b1fn
  have h1 : 0 < 1 - ε := by linarith
  have hc := cq_le ε hε
  have hc3 := cq_ge ε hε0 hε
  have h2 : 2 * ε / (1 - ε) ≤ 1 / 16 := by
    rw [div_le_iff₀ h1]; linarith
  have h3 : 1 / d ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd
  have h4 : 0 ≤ 1 / d := by positivity
  have := mul_le_mul hc (by linarith : 1 + 1 / d ≤ 1 + 1 / 16) (by linarith) (by norm_num)
  norm_num at this ⊢
  linarith

theorem b3_le (ε : ℝ) (hε : ε ≤ 1 / 33) : b3fn ε ≤ 1.732 := by
  unfold b3fn
  have h1 : 0 < 1 - ε := by linarith
  have hc := cq_le ε hε
  have hu := inv_one_sub_le ε hε
  have hu0 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.mpr h1.le
  have h2 : ((1 - ε)⁻¹) ^ 2 ≤ (33 / 32) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have e : cq ε / (2 * (1 - ε) ^ 2) = cq ε * ((1 - ε)⁻¹) ^ 2 / 2 := by field_simp
  rw [e]
  have := mul_le_mul hc h2 (by positivity) (by norm_num)
  norm_num at this h2 ⊢
  linarith

/-- the polynomial step of Theorem `mom` (b). -/
theorem m3_poly_le (ε τ : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33) (hτ : 0 ≤ τ) :
    1 + cq ε * τ + b3fn ε * τ ^ 2 ≤ b3fn ε * (1 + τ) ^ 2 := by
  have h1 : 0 < 1 - ε := by linarith
  have hc3 := cq_ge ε hε0 hε
  have hsq : (1 - ε) ^ 2 ≤ 1 := by nlinarith
  have hb : cq ε ≤ 2 * b3fn ε := by
    unfold b3fn
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hb3 : 1 ≤ b3fn ε := by
    unfold b3fn
    rw [le_div_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hb3) (by norm_num : (0:ℝ) ≤ 1),
    mul_nonneg (sub_nonneg.mpr hb) hτ]

/-- `√8 · Λ'(Γ, M) ≤ 2.04 √Γ` whenever `Γ ≥ 56.44` and `M ≤ (1-ε)⁻² Γ / 56.44`
(`ThetaFree.Lam'`). -/
theorem kappa0_le (d ε Γ M : ℝ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hΓ : 56.44 ≤ Γ) (hM : M * 56.44 ≤ ThetaFree.bEps ε * Γ) :
    Real.sqrt 8 * ThetaFree.Lam' d ε Γ M ≤ 2.04 * Real.sqrt Γ := by
  have hΓ0 : 0 < Γ := by linarith
  have h := ThetaFree.sqrt8_Lam'_le d ε Γ M hd hε0 hε hΓ0.le
  have hss : Real.sqrt Γ ^ 2 = Γ := Real.sq_sqrt hΓ0.le
  have hs56 : 7.51 ≤ Real.sqrt Γ :=
    le_trans (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_sqrt hΓ)
  -- √M ≤ 0.1373 √Γ
  have hM2 : Real.sqrt M ≤ 0.1373 * Real.sqrt Γ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hss]
    have : ThetaFree.bEps ε * Γ ≤ (33 / 32) ^ 2 * Γ :=
      mul_le_mul_of_nonneg_right (ThetaFree.bEps_le hε) hΓ0.le
    nlinarith
  nlinarith

end LogFree
