import ExactEntropy.Variance.Pointwise
import ExactEntropy.ThetaFree.Assembly

/-!
# LogFree/Scalar: the constants of the log-free variance bound

All at `0 ≤ ε ≤ 1/33`, `d ≥ 16`: `cq_le`, `cq_ge`, `b1_le` for the recursion of `m̃₃` (`LogFree/StepM3`), and `kappa0_le` for
`LogFree/VarianceBound`.
-/

open Real Finset

noncomputable section

namespace LogFree

/-! ## Constants (all at `0 ≤ ε ≤ 1/33`, `d ≥ 16`) -/

/-- `c_q = 3/(1-ε)² + 2ε/(1-ε)³` -/
def cq (ε : ℝ) : ℝ := 3 / (1 - ε) ^ 2 + 2 * ε / (1 - ε) ^ 3

/-- `b₁(ε,d) = 3(1 + 2ε/(1-ε)) + c_q (1 + 1/d)` -/
def b1fn (ε d : ℝ) : ℝ := 3 * (1 + 2 * ε / (1 - ε)) + cq ε * (1 + 1 / d)

/-- `(1 - ε)⁻¹ ≤ 33/32` for `ε ≤ 1/33` (`ThetaFree.inv_one_sub_le`, spelled with `⁻¹`). -/
theorem inv_one_sub_le (ε : ℝ) (hε : ε ≤ 1 / 33) : (1 - ε)⁻¹ ≤ 33 / 32 := by
  simpa only [one_div] using ThetaFree.inv_one_sub_le hε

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

/-- `√8 · Λ'(Γ, M) ≤ 2.12 √Γ` whenever `Γ ≥ 48` and `M ≤ 1.6285 Γ / 48` (`ThetaFree.Lam'`). -/
theorem kappa0_le (d ε Γ M : ℝ) (hd : 16 ≤ d) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 33)
    (hΓ : 48 ≤ Γ) (hM : M * 48 ≤ 1.6285 * Γ) :
    Real.sqrt 8 * ThetaFree.Lam' d ε Γ M ≤ 2.12 * Real.sqrt Γ := by
  have hΓ0 : 0 < Γ := by linarith
  have h := ThetaFree.sqrt8_Lam'_le d ε Γ M hd hε0 hε hΓ0.le
  have hss : Real.sqrt Γ ^ 2 = Γ := Real.sq_sqrt hΓ0.le
  have hs48 : 6.928 ≤ Real.sqrt Γ :=
    le_trans (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_sqrt hΓ)
  -- √M ≤ 0.1842 √Γ
  have hM2 : Real.sqrt M ≤ 0.1842 * Real.sqrt Γ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hss]
    nlinarith only [hM, hΓ0]
  nlinarith only [h, hs48, hM2]

end LogFree
