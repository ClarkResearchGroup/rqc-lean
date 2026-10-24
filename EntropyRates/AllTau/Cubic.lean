import EntropyRates.AllTau.Defs
import EntropyRates.AllTau.Holder
import EntropyRates.AllTau.Renyi
import EntropyRates.AllTau.LogZ
import Mathlib.Analysis.Complex.ExponentialBounds
import RqcLean.Spectral.PowerSums

/-!
# Rate note 4, Proposition 3.5 (cubic remainder, l. 270–296): scalar form and process glue

* `cubic_scalar` (inputs (i)–(iii), l. 287–292): `𝒰 = Covariance.Ub d τ ε ≤ s_τ²M_τ/d⁴` (as in `Coefficient.mom_scalar`:
  `12.3ε ≤ 0.373`, `Coefficient.Mb_le_MT`), so `𝒰^{3/4} ≤ e^{9/16} y^{3/2}/d³ ≤ 1.76 y√y/d³` (`y = yT τ`);
  `1 + 3·0.15^{1/4} ≤ 2.89`; `√ℳ ≤ √M_τ = e^{3/8}(1 + 1.19τ)` and `e^{3/8}(1 + 1.19τ) + e³ ≤ 21.6 + 1.74τ`.
* `cubic_bound` (**Prop. 3.5** on the process; drop-in replacement for `Coefficient.mom_bound` in `Main.main_eps2`,
  same hypotheses): `|E log Z + Var Z/2 + E[Gζ³]| ≤ R_c(τ)/d³`. **Interface change**: the note (and this lemma)
  bound the *sum* `(E log Z + Var Z/2) + E[Gζ³]` (the identity of Prop. 3.5 needs both together), whereas
  `Coefficient.mom_bound` bounds `|E log Z + Var Z/2| + |E[Gζ³]|`; the triangle step of `Main.main_eps4_q` is adjusted
  accordingly (9 terms instead of 10).
-/

open MeasureTheory Real

noncomputable section

namespace AllTau

/-- `e^{3/8} ≤ 1.455` (Taylor bound). -/
private theorem cubic_exp38_le : Real.exp (3 / 8 : ℝ) ≤ 1.455 := by
  have h := Real.exp_bound' (x := 3 / 8) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{3/8}·√(e^{3/8}) ≤ 1.76`. -/
private theorem cubic_exp38sqrt_le :
    Real.exp (3 / 8 : ℝ) * √(Real.exp (3 / 8 : ℝ)) ≤ 1.76 := by
  have he38_0 : (0:ℝ) ≤ Real.exp (3 / 8 : ℝ) := (Real.exp_pos _).le
  have hsqrt_e38_le : √(Real.exp (3 / 8 : ℝ)) ≤ 1.2063 := by
    have h1 : √(Real.exp (3 / 8 : ℝ)) ≤ √(1.455:ℝ) := Real.sqrt_le_sqrt cubic_exp38_le
    have h2 : √(1.455:ℝ) ≤ 1.2063 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  calc Real.exp (3 / 8 : ℝ) * √(Real.exp (3 / 8 : ℝ))
      ≤ 1.455 * 1.2063 :=
        mul_le_mul cubic_exp38_le hsqrt_e38_le (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 1.76 := by norm_num

/-- `e^{3/4} = e^{3/8}·e^{3/8}`. -/
private theorem cubic_exp34_eq :
    Real.exp ((3:ℝ) / 4) = Real.exp (3 / 8) * Real.exp (3 / 8) := by
  rw [← Real.exp_add]; congr 1; norm_num

/-- `e³ ≤ 20.09`. -/
private theorem cubic_exp3_le : Real.exp (3:ℝ) ≤ 20.09 := by
  have heq3 : Real.exp (3:ℝ) = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp (1:ℝ) < 2.7182818286 := Real.exp_one_lt_d9
  have h0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp (1:ℝ) ^ 3 < (2.7182818286:ℝ) ^ 3 := pow_lt_pow_left₀ h1 h0 (by norm_num)
  rw [heq3]
  nlinarith [h2]

/-- `√√0.15 ≤ 0.63`. -/
private theorem cubic_sqrt015_le : √(√(0.15:ℝ)) ≤ 0.63 := by
  have h1 : √(0.15:ℝ) ≤ 0.3969 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : √(√(0.15:ℝ)) ≤ √(0.3969:ℝ) := Real.sqrt_le_sqrt h1
  have h3 : √(0.3969:ℝ) = 0.63 := by
    rw [show (0.3969:ℝ) = (0.63:ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith [h2, h3]

/-- Prop. 3.5, polynomial form -/
theorem cubic_scalar (d τ ε : ℝ) (hd : 16 ≤ d) (hτ : 0 ≤ τ) (hτd : τ ≤ d / 8) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 33) :
    √(Covariance.Ub d τ ε) * √(√(Covariance.Ub d τ ε))
        * (1 + 3 * √(√0.15) + Real.log (√(FluctSimple.Mb d τ ε) + exp 3))
      ≤ Rc τ / d ^ 3 := by
  have hd0 : 0 < d := by linarith
  have hsτ : 0 ≤ √τ := Real.sqrt_nonneg _
  set a := 3.25 * τ + 12.3 * ε * √τ with ha
  set s := Coefficient.sT τ with hs
  set M := FluctSimple.Mb d τ ε with hM
  set T := Coefficient.MT τ with hT
  have hsdef : s = 3.25 * τ + 0.373 * √τ := rfl
  have ha0 : 0 ≤ a := by positivity
  have has : a ≤ s := by rw [hsdef]; nlinarith [mul_le_mul_of_nonneg_right hε hsτ]
  have hs0 : 0 ≤ s := ha0.trans has
  have hM0 : 0 ≤ M := by rw [hM]; unfold FluctSimple.Mb; positivity
  have hMT : M ≤ T := Coefficient.Mb_le_MT d τ ε hd hτ hτd hε0 hε
  have hT0 : 0 ≤ T := hM0.trans hMT
  have hUb : Covariance.Ub d τ ε = a ^ 2 * M / d ^ 4 := rfl
  have hU0 : 0 ≤ Covariance.Ub d τ ε := by rw [hUb]; positivity
  set U' := s ^ 2 * T / d ^ 4 with hU'
  have hUU' : Covariance.Ub d τ ε ≤ U' := by rw [hUb, hU']; gcongr
  -- `Ub^{3/4} ≤ √U' · √√U'`
  have hpow34_mono : √(Covariance.Ub d τ ε) * √(√(Covariance.Ub d τ ε)) ≤ √U' * √(√U') := by gcongr
  -- decompose `√U' · √√U'` via `c := √T`
  set c := √T with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = T := Real.sq_sqrt hT0
  have hsqU' : √U' = s * c / d ^ 2 := by
    rw [hU', show s ^ 2 * T / d ^ 4 = (s * c / d ^ 2) ^ 2 by rw [← hc2]; ring,
      Real.sqrt_sq (by positivity)]
  have hsqsqU' : √(√U') = √s * √c / d := by
    rw [hsqU', show s * c / d ^ 2 = (√s * √c / d) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt hs0, Real.sq_sqrt hc0],
      Real.sqrt_sq (by positivity)]
  have hpow34_eq : √U' * √(√U') = s * √s * (c * √c) / d ^ 3 := by
    rw [hsqsqU', hsqU']
    field_simp
  -- `c·√c ≤ 1.76·(1+1.19τ)·√(1+1.19τ)`, via `exp(3/4) = exp(3/8)²`
  have he38_0 : (0:ℝ) ≤ Real.exp (3 / 8 : ℝ) := (Real.exp_pos _).le
  have h1_19_nonneg : (0:ℝ) ≤ 1 + 1.19 * τ := by linarith
  have hTeq : T = (Real.exp (3 / 8) * (1 + 1.19 * τ)) ^ 2 := by
    rw [hT]; unfold Coefficient.MT; rw [cubic_exp34_eq]; ring
  have hc_eq : c = Real.exp (3 / 8) * (1 + 1.19 * τ) := by
    rw [hc, hTeq, Real.sqrt_sq (by positivity)]
  have h1_19_sqrt_nonneg : (0:ℝ) ≤ (1 + 1.19 * τ) * √(1 + 1.19 * τ) := by positivity
  have hccsqrt_le : c * √c ≤ 1.76 * ((1 + 1.19 * τ) * √(1 + 1.19 * τ)) := by
    have heq : c * √c
        = Real.exp (3 / 8) * √(Real.exp (3 / 8)) * ((1 + 1.19 * τ) * √(1 + 1.19 * τ)) := by
      rw [hc_eq, Real.sqrt_mul he38_0]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right cubic_exp38sqrt_le h1_19_sqrt_nonneg
  -- assemble `Ub^{3/4} ≤ 1.76·yT·√yT/d³`
  have hs_sqrt_nonneg : (0:ℝ) ≤ s * √s := by positivity
  have hpow34_bound : s * √s * (c * √c) / d ^ 3
      ≤ s * √s * (1.76 * ((1 + 1.19 * τ) * √(1 + 1.19 * τ))) / d ^ 3 := by
    gcongr
  have hyT_eq : AllTau.yT τ = s * (1 + 1.19 * τ) := rfl
  have hsqrt_yT_eq : √(AllTau.yT τ) = √s * √(1 + 1.19 * τ) := by
    rw [hyT_eq, Real.sqrt_mul hs0]
  have hfinal_eq : s * √s * (1.76 * ((1 + 1.19 * τ) * √(1 + 1.19 * τ))) / d ^ 3
      = 1.76 * (AllTau.yT τ * √(AllTau.yT τ)) / d ^ 3 := by
    rw [hsqrt_yT_eq, hyT_eq]; ring
  have hUbpow_le : √(Covariance.Ub d τ ε) * √(√(Covariance.Ub d τ ε))
      ≤ 1.76 * (AllTau.yT τ * √(AllTau.yT τ)) / d ^ 3 := by
    calc √(Covariance.Ub d τ ε) * √(√(Covariance.Ub d τ ε))
        ≤ √U' * √(√U') := hpow34_mono
      _ = s * √s * (c * √c) / d ^ 3 := hpow34_eq
      _ ≤ s * √s * (1.76 * ((1 + 1.19 * τ) * √(1 + 1.19 * τ))) / d ^ 3 := hpow34_bound
      _ = 1.76 * (AllTau.yT τ * √(AllTau.yT τ)) / d ^ 3 := hfinal_eq
  have hUbpow_nonneg : (0:ℝ) ≤ √(Covariance.Ub d τ ε) * √(√(Covariance.Ub d τ ε)) := by positivity
  -- the logarithmic factor
  have hMb_le_c : √M ≤ c := by
    rw [hc]; exact Real.sqrt_le_sqrt hMT
  have hMb_e3_le : √M + exp 3 ≤ 21.6 + 1.74 * τ := by
    have hc_le : c ≤ 1.455 * (1 + 1.19 * τ) := by
      rw [hc_eq]; exact mul_le_mul_of_nonneg_right cubic_exp38_le h1_19_nonneg
    linarith [hMb_le_c, hc_le, cubic_exp3_le]
  have hMb_e3_pos : (0:ℝ) < √M + exp 3 := by positivity
  have hlog_le : Real.log (√M + exp 3) ≤ Real.log (21.6 + 1.74 * τ) :=
    Real.log_le_log hMb_e3_pos hMb_e3_le
  have hlogfactor_le : 1 + 3 * √(√(0.15:ℝ)) + Real.log (√M + exp 3) ≤ AllTau.Lam τ := by
    unfold AllTau.Lam
    linarith [cubic_sqrt015_le, hlog_le]
  have hlogfactor_nonneg : (0:ℝ) ≤ 1 + 3 * √(√(0.15:ℝ)) + Real.log (√M + exp 3) := by
    have h3le : (3:ℝ) ≤ Real.log (√M + exp 3) := by
      have h1 : Real.log (exp 3) ≤ Real.log (√M + exp 3) :=
        Real.log_le_log (Real.exp_pos 3) (by nlinarith [Real.sqrt_nonneg M])
      rwa [Real.log_exp] at h1
    have h0 : (0:ℝ) ≤ √(√(0.15:ℝ)) := Real.sqrt_nonneg _
    linarith
  have hLam_nonneg : (0:ℝ) ≤ AllTau.Lam τ := hlogfactor_nonneg.trans hlogfactor_le
  have hyT_nonneg' : (0:ℝ) ≤ AllTau.yT τ := by rw [hyT_eq]; exact mul_nonneg hs0 h1_19_nonneg
  have hRHS_nonneg : (0:ℝ) ≤ 1.76 * (AllTau.yT τ * √(AllTau.yT τ)) / d ^ 3 := by
    have hprod : (0:ℝ) ≤ AllTau.yT τ * √(AllTau.yT τ) := mul_nonneg hyT_nonneg' (Real.sqrt_nonneg _)
    exact div_nonneg (mul_nonneg (by norm_num) hprod) (by positivity)
  have hfinal := mul_le_mul hUbpow_le hlogfactor_le hlogfactor_nonneg hRHS_nonneg
  have hRcRw : 1.76 * (AllTau.yT τ * √(AllTau.yT τ)) / d ^ 3 * AllTau.Lam τ = Rc τ / d ^ 3 := by
    unfold Rc; ring
  rw [hRcRw] at hfinal
  exact hfinal

/-- **Proposition 3.5** on the process (glue) -/
theorem cubic_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : IsUnit B.det)
    (htr : (Setting.stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (Setting.stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (Setting.stepC B) 2)
    (t : ℕ) (hτd : Rqc.PowerSums.κ d (Setting.stepC B) * t ≤ (d : ℝ) / 8) :
    |∫ U, Real.log (Walk.Z B t U) ∂Walk.P t + (∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t) / 2
        + ∫ U, Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 ∂Walk.P t|
      ≤ Rc (Rqc.PowerSums.κ d (Setting.stepC B) * t) / (d : ℝ) ^ 3 := by
  have hd0 : 0 < d := by omega
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  set τ := Rqc.PowerSums.κ d (Setting.stepC B) * t with hτdef
  set ε := Rqc.PowerSums.ε (Setting.stepC B)
  have hκ := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hτ0 : 0 ≤ τ := mul_nonneg hκ.le (Nat.cast_nonneg t)
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hZpos : ∀ U, 0 < Walk.Z B t U := Fluct.Z_pos B hd0 hB t
  have hZc := Walk.continuous_Z B hB t
  have hDc := Walk.continuous_Dhat B hB t
  have hmc := Walk.continuous_m2 B hB t
  have hGc : Continuous fun U => Walk.Dhat B t U / Walk.Z B t U :=
    hDc.div hZc fun U => (hZpos U).ne'
  have hm2nn : ∀ U, 0 ≤ Walk.m2 B t U := fun U => by
    rw [Fluct.m2_eq]
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg d)
  have hJ := jensen_logpow4 (μ := Walk.P t) (Walk.m2 B t) hm2nn
    (Walk.integrable_of_continuous_path hmc)
    (Walk.integrable_of_continuous_path
      (((hmc.add continuous_const).log fun U =>
        (add_pos_of_nonneg_of_pos (hm2nn U) (Real.exp_pos 3)).ne').pow 4))
  have habs := cubic_abstract (μ := Walk.P t) (fun f hf => Walk.integrable_of_continuous_path hf)
    (Walk.Z B t) (fun U => Walk.Dhat B t U / Walk.Z B t U) (Walk.m2 B t) hZc hGc hmc hZpos hm2nn
    (fun U => (G_sandwich B hd0 hB t U).1) (fun U => (G_sandwich B hd0 hB t U).2)
    (Walk.EZ B hd0 hB htr t) hJ _ _ _ (Covariance.zeta4 B hd hB htr hε t)
    (logZ_four_le B hd hB htr hε t hτd) (Em2_le_sqrt B (by omega) hB htr hε t)
  exact habs.trans (cubic_scalar d τ ε hdR hτ0 hτd hε0 hε)

end AllTau
