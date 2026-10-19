import ExactEntropy.Rate3.Defs

/-!
# Rate note 4, §2/§5: the AM–GM absorption at order `d⁻⁴` (l. 165–167, 326, 334–337)

`absorb4`: for `0 ≤ q ≤ ε`, `c ≥ 0`, `d ≥ 1`,
`q(τ/d²·(15.01 + 15.48 log d + 0.51τ) + c/d²) ≤ ε²/2 + (P(τ)(1 + log d) + c)²/(2d⁴)`
(`τ(15.01 + 15.48L + 0.51τ) ≤ P(τ)(1+L)` coefficientwise as in `Rate3.absorb`; then `qA ≤ εA ≤ ε²/2 + A²/2`).
`c = 0` gives Theorem 1; `c = τ/2` (the `φ_d → φ` gap of [PG] Lemma 1) gives Corollary 1.2.
Unlike `Rate3.absorb`, no `(1 + log d)² ≤ 0.89d` step (the square stays at order `d⁻⁴`).
-/

open Real

namespace Rate4

theorem absorb4 (d q ε τ c : ℝ) (hd : 1 ≤ d) (hq0 : 0 ≤ q) (hq : q ≤ ε) (hτ : 0 ≤ τ) (hc : 0 ≤ c) :
    q * (τ / d ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ) + c / d ^ 2)
      ≤ ε ^ 2 / 2 + (Rate3.Pt τ * (1 + Real.log d) + c) ^ 2 / (2 * d ^ 4) := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hL0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  set L := Real.log d with hLdef
  -- τ(15.01+15.48L+0.51τ) ≤ P(τ)(1+L): coefficientwise, 15.01 ≤ 15.5, 15.48 ≤ 15.5.
  have hcond1 : τ * (15.01 + 15.48 * L + 0.51 * τ) ≤ Rate3.Pt τ * (1 + L) := by
    unfold Rate3.Pt
    nlinarith [mul_nonneg hτ hL0, mul_nonneg (mul_nonneg hτ hτ) hL0, hτ, hL0]
  set A := τ / d ^ 2 * (15.01 + 15.48 * L + 0.51 * τ) + c / d ^ 2 with hAdef
  set M := (Rate3.Pt τ * (1 + L) + c) / d ^ 2 with hMdef
  have hXnn : 0 ≤ (15.01 + 15.48 * L + 0.51 * τ) := by linarith
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hAM : A ≤ M := by
    rw [hAdef, hMdef]
    have : τ / d ^ 2 * (15.01 + 15.48 * L + 0.51 * τ) + c / d ^ 2
        = (τ * (15.01 + 15.48 * L + 0.51 * τ) + c) / d ^ 2 := by field_simp
    rw [this]
    gcongr
  have hM0 : 0 ≤ M := le_trans hA0 hAM
  have hA2M2 : A ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hA0 hAM 2
  have hMsq : M ^ 2 = (Rate3.Pt τ * (1 + L) + c) ^ 2 / d ^ 4 := by
    rw [hMdef]; field_simp
  have hqA : q * A ≤ ε * A := mul_le_mul_of_nonneg_right hq hA0
  have hAMGM : ε * A ≤ ε ^ 2 / 2 + A ^ 2 / 2 := by nlinarith [sq_nonneg (ε - A)]
  have hfinal : (Rate3.Pt τ * (1 + L) + c) ^ 2 / (2 * d ^ 4) = M ^ 2 / 2 := by
    rw [hMsq]; ring
  rw [hfinal]
  linarith

end Rate4
