import ExactEntropy.EulerMaclaurin
import RqcLean.Analysis.EulerMaclaurin

/-!
# Rate note §8: the `K(τ)` bound used by `Rate2.Main`

* `K_le_rate`: `K(τ) ≤ τ⁴(1.84 + 0.2τ)/720` (`6 − e^{−τ}(6+6τ+3τ²+τ³) = 6 P[Poisson(τ) ≥ 4] ∈ [0, τ⁴/4]`),
  used by `Rate2.Main`.
-/

noncomputable section

namespace Rate

/-- the Poisson-tail remainder `1 - e^{-s}(1+s+s²/2+s³/6)`, used for `K_le_rate`
(analogous to `Rqc.EulerMaclaurin.R`, one Taylor order lower). -/
private def rate_Q (s : ℝ) : ℝ := 1 - Real.exp (-s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6)

private theorem hasDerivAt_rate_Q (s : ℝ) : HasDerivAt rate_Q (Real.exp (-s) * s ^ 3 / 6) s := by
  unfold rate_Q
  have hP : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6) (1 + s + s ^ 2 / 2) s := by
    have := (((hasDerivAt_id s).const_add 1).add ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 3 s).div_const 6)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  refine (((Rqc.EulerMaclaurin.hasDerivAt_expneg s).mul hP).const_sub 1).congr_deriv ?_
  ring

private theorem rate_Q_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rate_Q s :=
  Rqc.EulerMaclaurin.nonneg_of_deriv_nonneg hasDerivAt_rate_Q (by simp [rate_Q])
    (fun x _ => by positivity) hs

private theorem rate_Q_le {s : ℝ} (hs : 0 ≤ s) : rate_Q s ≤ s ^ 4 / 24 := by
  have h : ∀ x, HasDerivAt (fun s : ℝ => s ^ 4 / 24 - rate_Q s)
      (x ^ 3 / 6 * (1 - Real.exp (-x))) x := fun x => by
    refine (((hasDerivAt_pow 4 x).div_const 24).sub (hasDerivAt_rate_Q x)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have := Rqc.EulerMaclaurin.nonneg_of_deriv_nonneg h (by simp [rate_Q]) (fun x hx => by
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
  have hf_nonneg : 0 ≤ 6 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3) := by
    rw [hfeq]; linarith
  have hf_le : 6 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3) ≤ τ ^ 4 / 4 := by
    rw [hfeq]; linarith
  have habs : |6 - τ ^ 4 / 4 - Real.exp (-τ) * (6 + 6 * τ + 3 * τ ^ 2 + τ ^ 3)| ≤ τ ^ 4 / 4 := by
    rw [abs_le]; constructor <;> linarith
  have he1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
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

end Rate
