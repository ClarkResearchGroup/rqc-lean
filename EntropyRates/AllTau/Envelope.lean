import ExactEntropy.EulerMaclaurinJ
import EntropyRates.AllTau.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rate note 4, Corollary 1.1 and Proposition 7.1 (Lean forms, **no computer-assisted cells**)

* `Rc_le`, `brackets_le`, `R4_le` (Corollary 1.1, Lean form): `R₄(τ) ≤ 150(1+τ)³log(2+τ)` for `τ ≥ 0`, termwise:
  `√τ ≤ (1+τ)/2` so `s_τ ≤ 3.4365(1+τ)`; `1 + 1.19τ ≤ 1.19(1+τ)`; `y ≤ 4.0895(1+τ)²`, `y√y ≤ 8.271(1+τ)³`;
  `21.6 + 1.74τ ≤ 10.8(2+τ)`, `Λ ≤ 5.27 + log(2+τ) ≤ (5.27/log 2 + 1)log(2+τ)`; so `R_c ≤ 125.3 H`;
  `ℓ_τ ≤ 1.134 + log(2+τ)`, brackets `≤ (5.644/log 2 + 0.635)H ≤ 8.79 H`. (Numerically `sup R₄/H = 38.3`;
  `notes/rate4_formal_checks/envelope.py`.) **Deviation**: 150 in place of the note's computer-checked 33.
* `d4_coeff_le`: `(P(τ)(1+L) + τ/2)²/2 + K̃(τ) ≤ 9(1+τ)⁴(1+L)²` for `L ≥ 0` (`τ(16 + 0.51τ) ≤ 4.2(1+τ)²`,
  `K̃ ≤ τ⁴/1440 + τ³/540 ≤ 0.0026(1+τ)⁴`).
* `alltau_scalar` (Prop. 7.1, the case `τ > d/8`, Lean form): for `d ≥ 16`, `d < 8τ`,
  `log(8τ) + 1/165 + (11/24)(1+τ)²/d² ≤ 1300(1+τ)³log(2+τ)/d³` (split `1300 = 1290 + 10`: `d³ < 512τ³`,
  `(1290/512 − 1)log 4 ≥ log 8 + 1/165`; `d³ < 8τd²`, `(10/8)log 4 ≥ 11/24`). **Deviation**: 1300 in place of the
  note's computer-checked 740 (`notes/rate4_formal_checks/alltau.py`: grid sup 701).
-/

open Real

noncomputable section

namespace AllTau

theorem Rc_le (τ : ℝ) (hτ : 0 ≤ τ) : Rc τ ≤ 126 * (1 + τ) ^ 3 * Real.log (2 + τ) := by
  have hsqrt_τ_le : √τ ≤ (1 + τ) / 2 := by nlinarith [sq_nonneg (√τ - 1), Real.sq_sqrt hτ]
  have hsT_le : Coefficient.sT τ ≤ 3.4365 * (1 + τ) := by
    unfold Coefficient.sT; nlinarith [hsqrt_τ_le]
  have h1_19_nonneg : (0:ℝ) ≤ 1 + 1.19 * τ := by linarith
  have h1_19_le : 1 + 1.19 * τ ≤ 1.19 * (1 + τ) := by linarith
  have hyT_le : AllTau.yT τ ≤ 4.0895 * (1 + τ) ^ 2 := by
    unfold AllTau.yT
    have h := mul_le_mul hsT_le h1_19_le h1_19_nonneg (by positivity : (0:ℝ) ≤ 3.4365 * (1 + τ))
    nlinarith [h, sq_nonneg (1 + τ)]
  have hsqrt_yT_le : √(AllTau.yT τ) ≤ 2.0223 * (1 + τ) := by
    have h1 : √(AllTau.yT τ) ≤ √(4.0895 * (1 + τ) ^ 2) := Real.sqrt_le_sqrt hyT_le
    have h2 : √(4.0895 * (1 + τ) ^ 2) = √(4.0895:ℝ) * (1 + τ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    have h3 : √(4.0895:ℝ) ≤ 2.0223 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc √(AllTau.yT τ) ≤ √(4.0895 * (1 + τ) ^ 2) := h1
      _ = √(4.0895:ℝ) * (1 + τ) := h2
      _ ≤ 2.0223 * (1 + τ) := by nlinarith [h3]
  have hsT_nonneg : (0:ℝ) ≤ Coefficient.sT τ := by
    unfold Coefficient.sT; nlinarith [Real.sqrt_nonneg τ]
  have hyT_nonneg : (0:ℝ) ≤ AllTau.yT τ := by
    unfold AllTau.yT; exact mul_nonneg hsT_nonneg h1_19_nonneg
  have hyTsqrt_le : AllTau.yT τ * √(AllTau.yT τ) ≤ 8.271 * (1 + τ) ^ 3 := by
    have h := mul_le_mul hyT_le hsqrt_yT_le (Real.sqrt_nonneg _)
      (by positivity : (0:ℝ) ≤ 4.0895 * (1 + τ) ^ 2)
    nlinarith [h, sq_nonneg (1 + τ), hτ]
  have h216_le : (21.6:ℝ) + 1.74 * τ ≤ 10.8 * (2 + τ) := by nlinarith
  have hpos1 : (0:ℝ) < 21.6 + 1.74 * τ := by positivity
  have hlog216_le : Real.log (21.6 + 1.74 * τ) ≤ Real.log (10.8 * (2 + τ)) :=
    Real.log_le_log hpos1 h216_le
  have hlogmul : Real.log (10.8 * (2 + τ)) = Real.log 10.8 + Real.log (2 + τ) :=
    Real.log_mul (by norm_num) (by positivity)
  have hlog108_le : Real.log (10.8:ℝ) ≤ 2.4 := by
    have he1 : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he04 : (2797/1875:ℝ) ≤ Real.exp 0.4 := by
      have h := Real.sum_le_exp_of_nonneg (x := (0.4:ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexp24eq : Real.exp (2.4:ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 0.4 := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    have hexp24_gt : (10.8:ℝ) < Real.exp 2.4 := by
      rw [hexp24eq]
      nlinarith [he1, he04, Real.exp_pos (1:ℝ)]
    calc Real.log (10.8:ℝ) ≤ Real.log (Real.exp 2.4) :=
          Real.log_le_log (by norm_num) hexp24_gt.le
      _ = 2.4 := Real.log_exp 2.4
  have hLam_le : AllTau.Lam τ ≤ 5.29 + Real.log (2 + τ) := by
    unfold AllTau.Lam
    have h := hlog216_le.trans_eq hlogmul
    linarith [h, hlog108_le]
  have hlog2_ge : Real.log 2 ≤ Real.log (2 + τ) := Real.log_le_log (by norm_num) (by linarith)
  have hlam_ge : (0.693147:ℝ) ≤ Real.log (2 + τ) := by
    linarith [Real.log_two_gt_d9, hlog2_ge]
  have hLam_le2 : AllTau.Lam τ ≤ 8.65 * Real.log (2 + τ) := by linarith [hLam_le, hlam_ge]
  have hLam_nonneg : (0:ℝ) ≤ AllTau.Lam τ := by
    unfold AllTau.Lam
    have : (0:ℝ) ≤ Real.log (21.6 + 1.74 * τ) :=
      Real.log_nonneg (by linarith)
    linarith
  unfold AllTau.Rc
  have hRcstep := mul_le_mul hyTsqrt_le hLam_le2 hLam_nonneg
    (by positivity : (0:ℝ) ≤ 8.271 * (1 + τ) ^ 3)
  have hAnn : (0:ℝ) ≤ (1 + τ) ^ 3 * Real.log (2 + τ) := by
    have hcube_nonneg : (0:ℝ) ≤ (1 + τ) ^ 3 := by positivity
    exact mul_nonneg hcube_nonneg (by linarith [hlam_ge])
  nlinarith [hRcstep, hAnn]

theorem brackets_le (τ : ℝ) (hτ : 0 ≤ τ) :
    0.084 * (1 + τ) ^ 3 + ((0.635 * Coefficient.ellT τ + 3.840) * (1 + τ) ^ 3 + τ ^ 3)
      ≤ 9 * (1 + τ) ^ 3 * Real.log (2 + τ) := by
  have hellT_le : Coefficient.ellT τ ≤ 1.134 + Real.log (2 + τ) := by
    unfold Coefficient.ellT
    have h1 : Real.log (1 + τ) ≤ Real.log (2 + τ) := Real.log_le_log (by linarith) (by linarith)
    linarith
  have hτ3_le : τ ^ 3 ≤ (1 + τ) ^ 3 := by nlinarith [sq_nonneg τ, hτ]
  have hlog2_ge : Real.log 2 ≤ Real.log (2 + τ) := Real.log_le_log (by norm_num) (by linarith)
  have hlam_ge : (0.693147:ℝ) ≤ Real.log (2 + τ) := by
    linarith [Real.log_two_gt_d9, hlog2_ge]
  have hcube_nonneg : (0:ℝ) ≤ (1 + τ) ^ 3 := by positivity
  have hbil : (0.693147:ℝ) * (1 + τ) ^ 3 ≤ Real.log (2 + τ) * (1 + τ) ^ 3 :=
    mul_le_mul_of_nonneg_right hlam_ge hcube_nonneg
  have hell_bil : 0.635 * Coefficient.ellT τ * (1 + τ) ^ 3
      ≤ 0.635 * (1.134 + Real.log (2 + τ)) * (1 + τ) ^ 3 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hellT_le (by norm_num : (0:ℝ) ≤ 0.635)) hcube_nonneg
  nlinarith [hbil, hell_bil, hτ3_le, hcube_nonneg]

/-- **Corollary 1.1** (Lean form): `R₄(τ) ≤ 150(1+τ)³ log(2+τ)` -/
theorem R4_le (τ : ℝ) (hτ : 0 ≤ τ) : R4 τ ≤ 150 * (1 + τ) ^ 3 * Real.log (2 + τ) := by
  unfold R4
  have h1 := brackets_le τ hτ
  have h2 := Rc_le τ hτ
  have hlog2_ge : Real.log 2 ≤ Real.log (2 + τ) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2_pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlam_pos : (0:ℝ) < Real.log (2 + τ) := lt_of_lt_of_le hlog2_pos hlog2_ge
  have hcube_nonneg : (0:ℝ) ≤ (1 + τ) ^ 3 := by positivity
  nlinarith [h1, h2, mul_nonneg hcube_nonneg hlam_pos.le]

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
  have hd0 : (0:ℝ) < d := by linarith
  have hτ0 : (0:ℝ) < τ := by linarith
  have h1τpos : (0:ℝ) < 1 + τ := by linarith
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
