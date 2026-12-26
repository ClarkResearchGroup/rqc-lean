import ExactEntropy.EulerMaclaurinJ
import EntropyRates.AllTau.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rate note 4, Corollary 1.1 and Proposition 7.1 (Lean forms, **no computer-assisted cells**)

* `R4_le` (Corollary 1.1, Lean form): `R₄(τ) ≤ 150(1+τ)³log(2+τ)` for `τ ≥ 0`, termwise: `y ≤ 4.0895(1+τ)²`,
  `1.66τ + 17.7√(τ(1+τ)) ≤ 19.36(1+τ)`. (Numerically `sup R₄/((1+τ)³log(2+τ)) < 34`.)
* `d4_coeff_le`: `(P(τ)(1+L) + τ/2)²/2 + K̃(τ) ≤ 9(1+τ)⁴(1+L)²` for `L ≥ 0` (`τ(16 + 0.51τ) ≤ 4.2(1+τ)²`,
  `K̃ ≤ τ⁴/1440 + τ³/540 ≤ 0.0026(1+τ)⁴`).
* `alltau_scalar` (Prop. 7.1, the case `τ > d/8`, Lean form): for `d ≥ 16`, `d < 8τ`,
  `log(8τ) + 1/165 + (11/24)(1+τ)²/d² ≤ 1300(1+τ)³log(2+τ)/d³` (split `1300 = 1290 + 10`: `d³ < 512τ³`,
  `(1290/512 − 1)log 4 ≥ log 8 + 1/165`; `d³ < 8τd²`, `(10/8)log 4 ≥ 11/24`). **Deviation**: 1300 in place of the
  note's computer-checked 740 (grid sup 701).
-/

open Real

noncomputable section

namespace AllTau

/-- **Corollary 1.1** (Lean form): `R₄(τ) ≤ 150(1+τ)³ log(2+τ)` -/
theorem R4_le (τ : ℝ) (hτ : 0 ≤ τ) : R4 τ ≤ 150 * (1 + τ) ^ 3 * Real.log (2 + τ) := by
  have hT : 0 ≤ 1 + τ := by linarith only [hτ]
  have hs : √τ ≤ (1 + τ) / 2 := by nlinarith only [sq_nonneg (√τ - 1), Real.sq_sqrt hτ]
  have hsT : Coefficient.sT τ ≤ 3.4365 * (1 + τ) := by
    unfold Coefficient.sT; nlinarith only [hs, hτ]
  have hsT0 : 0 ≤ Coefficient.sT τ := by unfold Coefficient.sT; positivity
  have hy : yT τ ≤ 4.0895 * (1 + τ) ^ 2 := by
    unfold yT
    have h := mul_le_mul hsT (show 1 + 1.19 * τ ≤ 1.19 * (1 + τ) by linarith only []) (by positivity)
      (by positivity : (0 : ℝ) ≤ 3.4365 * (1 + τ))
    nlinarith only [h, sq_nonneg (1 + τ)]
  have hr : √(τ * (1 + τ)) ≤ 1 + τ := by
    rw [Real.sqrt_le_left hT]; nlinarith only [hτ]
  have hb : 1.66 * τ + 17.7 * √(τ * (1 + τ)) ≤ 19.36 * (1 + τ) := by linarith only [hr]
  have h2 := mul_le_mul hy hb (by positivity) (by positivity : (0 : ℝ) ≤ 4.0895 * (1 + τ) ^ 2)
  have hl : Real.log (1 + τ) ≤ Real.log (2 + τ) := Real.log_le_log (by linarith only [hτ]) (by linarith only [])
  have hl2 : 0.693 ≤ Real.log (2 + τ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 2 + τ by linarith only [hτ])
    linarith only [this, Real.log_two_gt_d9]
  have hc : 0 ≤ (1 + τ) ^ 3 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hl hc
  have h4 := mul_le_mul_of_nonneg_right hl2 hc
  unfold R4
  nlinarith only [h2, h3, h4, hc]

theorem d4_coeff_le (τ L : ℝ) (hτ : 0 ≤ τ) (hL : 0 ≤ L) :
    (FirstOrderTerm.Pt τ * (1 + L) + τ / 2) ^ 2 / 2 + EulerMaclaurin.Ktilde τ ≤ 9 * (1 + τ) ^ 4 * (1 + L) ^ 2 := by
  have h1L_nonneg : (0:ℝ) ≤ 1 + L := by linarith
  have hstep1 : FirstOrderTerm.Pt τ * (1 + L) + τ / 2 ≤ τ * (16 + 0.51 * τ) * (1 + L) := by
    unfold FirstOrderTerm.Pt
    nlinarith [mul_nonneg hτ hL]
  have hstep2 : τ * (16 + 0.51 * τ) ≤ 4.2 * (1 + τ) ^ 2 := by
    nlinarith [sq_nonneg (369 * τ - 380)]
  have hstep3 : τ * (16 + 0.51 * τ) * (1 + L) ≤ 4.2 * (1 + τ) ^ 2 * (1 + L) :=
    mul_le_mul_of_nonneg_right hstep2 h1L_nonneg
  have hXY : FirstOrderTerm.Pt τ * (1 + L) + τ / 2 ≤ 4.2 * (1 + τ) ^ 2 * (1 + L) := hstep1.trans hstep3
  have hX_nonneg : (0:ℝ) ≤ FirstOrderTerm.Pt τ * (1 + L) + τ / 2 := by
    have : (0:ℝ) ≤ FirstOrderTerm.Pt τ := by unfold FirstOrderTerm.Pt; positivity
    positivity
  have hXsq : (FirstOrderTerm.Pt τ * (1 + L) + τ / 2) ^ 2 ≤ (4.2 * (1 + τ) ^ 2 * (1 + L)) ^ 2 := by
    gcongr
  have hexpand : (4.2 * (1 + τ) ^ 2 * (1 + L)) ^ 2 = 17.64 * (1 + τ) ^ 4 * (1 + L) ^ 2 := by ring
  have hfinal1 : (FirstOrderTerm.Pt τ * (1 + L) + τ / 2) ^ 2 / 2 ≤ 8.82 * (1 + τ) ^ 4 * (1 + L) ^ 2 := by
    nlinarith [hXsq, hexpand]
  have hKtilde_le : EulerMaclaurin.Ktilde τ ≤ τ ^ 4 / 1440 + τ ^ 3 / 540 := EulerMaclaurin.Ktilde_le τ hτ
  have hL2_ge1 : (1:ℝ) ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg L]
  have hpoly : τ ^ 4 / 1440 + τ ^ 3 / 540 ≤ 0.0026 * (1 + τ) ^ 4 := by
    have h1 : τ ^ 4 ≤ (1 + τ) ^ 4 := by
      apply pow_le_pow_left₀ hτ; linarith
    have h2 : τ ^ 3 ≤ (1 + τ) ^ 4 := by
      have h3 : τ ^ 3 ≤ (1 + τ) ^ 3 := by nlinarith [sq_nonneg τ]
      have h4 : (1 + τ) ^ 3 ≤ (1 + τ) ^ 4 :=
        pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1 + τ) (by norm_num)
      linarith
    nlinarith [h1, h2]
  have hstepK : (0:ℝ) ≤ 0.0026 * (1 + τ) ^ 4 := by positivity
  have hfinal2 : EulerMaclaurin.Ktilde τ ≤ 0.0026 * (1 + τ) ^ 4 * (1 + L) ^ 2 := by
    nlinarith [hKtilde_le, hpoly, mul_le_mul_of_nonneg_left hL2_ge1 hstepK]
  have hBnn : (0:ℝ) ≤ (1 + τ) ^ 4 * (1 + L) ^ 2 := by positivity
  nlinarith [hfinal1, hfinal2, hBnn]

/-- the trivial-bound branch of Prop. 7.1 -/
theorem alltau_scalar (d τ : ℝ) (hd : 16 ≤ d) (hτd : d < 8 * τ) :
    Real.log (8 * τ) + 1 / 165 + 11 / 24 * (1 + τ) ^ 2 / d ^ 2
      ≤ 1300 * (1 + τ) ^ 3 * Real.log (2 + τ) / d ^ 3 := by
  have hτ0 : (0:ℝ) < τ := by linarith
  have hd3pos : (0:ℝ) < d ^ 3 := by positivity
  have hd2pos : (0:ℝ) < d ^ 2 := by positivity
  set lam := Real.log (2 + τ) with hlamdef
  have hlogτ_le : Real.log τ ≤ lam := Real.log_le_log hτ0 (by linarith)
  have hlog8τ_eq : Real.log (8 * τ) = Real.log 8 + Real.log τ :=
    Real.log_mul (by norm_num) hτ0.ne'
  have hlog8_le : Real.log (8:ℝ) ≤ 2.0795 := by
    have h8 : (8:ℝ) = 2 ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9]
  have hlog4_ge : (1.386294:ℝ) ≤ Real.log (4:ℝ) := by
    have h4 : (4:ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  have hlam4 : Real.log (4:ℝ) ≤ lam := Real.log_le_log (by norm_num) (by linarith)
  have hlam_ge : (1.386294:ℝ) ≤ lam := hlog4_ge.trans hlam4
  have hd_lt8_1τ : d < 8 * (1 + τ) := by linarith
  -- part (b): the `11/24` term
  have hb_poly : 11 / 24 * (1 + τ) ^ 2 * d ≤ 10 * (1 + τ) ^ 3 * lam := by
    have hstep : 11 / 24 * (1 + τ) ^ 2 * d ≤ 11 / 24 * (1 + τ) ^ 2 * (8 * (1 + τ)) :=
      mul_le_mul_of_nonneg_left hd_lt8_1τ.le (by positivity)
    have heq : 11 / 24 * (1 + τ) ^ 2 * (8 * (1 + τ)) = 11 / 3 * (1 + τ) ^ 3 := by ring
    have hcube_nonneg : (0:ℝ) ≤ (1 + τ) ^ 3 := by positivity
    have hlam_scaled : (11 / 3 : ℝ) * (1 + τ) ^ 3 ≤ 10 * lam * (1 + τ) ^ 3 := by
      have h2 : (10:ℝ) * 1.386294 * (1 + τ) ^ 3 ≤ 10 * lam * (1 + τ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [hlam_ge]) hcube_nonneg
      nlinarith [h2, hcube_nonneg]
    calc 11 / 24 * (1 + τ) ^ 2 * d
        ≤ 11 / 24 * (1 + τ) ^ 2 * (8 * (1 + τ)) := hstep
      _ = 11 / 3 * (1 + τ) ^ 3 := heq
      _ ≤ 10 * lam * (1 + τ) ^ 3 := hlam_scaled
      _ = 10 * (1 + τ) ^ 3 * lam := by ring
  have hb : 11 / 24 * (1 + τ) ^ 2 / d ^ 2 ≤ 10 * (1 + τ) ^ 3 * lam / d ^ 3 := by
    rw [div_le_div_iff₀ hd2pos hd3pos]
    calc 11 / 24 * (1 + τ) ^ 2 * d ^ 3
        = (11 / 24 * (1 + τ) ^ 2 * d) * d ^ 2 := by ring
      _ ≤ (10 * (1 + τ) ^ 3 * lam) * d ^ 2 :=
          mul_le_mul_of_nonneg_right hb_poly (by positivity)
      _ = 10 * (1 + τ) ^ 3 * lam * d ^ 2 := by ring
  -- part (a): `log(8τ) + 1/165 + lam`
  have hcube : d ^ 3 < 512 * τ ^ 3 := by
    have h := pow_lt_pow_left₀ hτd (by linarith : (0:ℝ) ≤ d) (by norm_num : (3:ℕ) ≠ 0)
    nlinarith [h]
  have hτ3le : τ ^ 3 ≤ (1 + τ) ^ 3 := by nlinarith [sq_nonneg τ, hτ0.le]
  have hcube' : d ^ 3 < 512 * (1 + τ) ^ 3 := by nlinarith [hcube, hτ3le]
  have ha_poly : lam + Real.log 8 + 1 / 165 ≤ 1290 * (1 + τ) ^ 3 * lam / d ^ 3 := by
    rw [le_div_iff₀ hd3pos]
    have hsum_nonneg : (0:ℝ) ≤ lam + Real.log 8 + 1 / 165 := by
      have hlog8nn : (0:ℝ) ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      linarith
    have hstep1 : (lam + Real.log 8 + 1 / 165) * d ^ 3
        ≤ (lam + Real.log 8 + 1 / 165) * (512 * (1 + τ) ^ 3) :=
      mul_le_mul_of_nonneg_left hcube'.le hsum_nonneg
    have hcube_nonneg : (0:ℝ) ≤ (1 + τ) ^ 3 := by positivity
    have hnum : (512:ℝ) * (lam + Real.log 8 + 1 / 165) ≤ 1290 * lam := by
      nlinarith [hlog8_le, hlam_ge]
    have hstep2 : (lam + Real.log 8 + 1 / 165) * (512 * (1 + τ) ^ 3)
        ≤ 1290 * (1 + τ) ^ 3 * lam := by
      nlinarith [mul_le_mul_of_nonneg_right hnum hcube_nonneg]
    linarith [hstep1, hstep2]
  have hlog8τ_le : Real.log (8 * τ) + 1 / 165 + 11 / 24 * (1 + τ) ^ 2 / d ^ 2
      ≤ (lam + Real.log 8 + 1 / 165) + 11 / 24 * (1 + τ) ^ 2 / d ^ 2 := by
    rw [hlog8τ_eq]; linarith [hlogτ_le]
  have hcomb : 1290 * (1 + τ) ^ 3 * lam / d ^ 3 + 10 * (1 + τ) ^ 3 * lam / d ^ 3
      = 1300 * (1 + τ) ^ 3 * lam / d ^ 3 := by ring
  linarith [hlog8τ_le, ha_poly, hb, hcomb]

end AllTau
