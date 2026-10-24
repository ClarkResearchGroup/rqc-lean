import EntropyRates.FirstOrderTerm.Comparisons
import EntropyRates.FirstOrderTerm.Mean
import EntropyRates.Coefficient.Glue
import Mathlib.Analysis.Complex.ExponentialBounds
import RqcLean.Spectral.PowerSums

/-!
# Rate note 3, §9: proof of Theorem 1 and Corollary 1.2 (l. 90–109, 379–399)

* `absorb` (AM–GM, l. 392–395): `q(τ/d²)(15.01 + 15.48 log d + 0.51τ) ≤ ε²/2 + 0.445P(τ)²/d³` for `q ≤ ε`, `d ≥ 16`, `τ ≥ 0`
  (`τ(15.01 + 15.48L + 0.51τ) ≤ P(τ)(1+L)`, `(1+log d)²/d ≤ 0.8895` decreasing for `d ≥ e`);
* `Rprime_le`: `R′(τ) ≤ 490(1+τ)⁵` (**proved** from `Coefficient.Rcoef_le`: `P ≤ 15.5(1+τ)²`, `380 + 0.445·15.5² ≤ 490`);
* **`Main.main_eps2`** (Theorem 1): `|E S_t − (log d − D(τ) − q_sΦ(τ,d) + g(τ)/d²)| ≤ 15.4ε² + R′(τ)/d³`, `q_s = p₃/p₂`;
* `Main.main_eps2_envelope`: the same with `490(1+τ)⁵/d³`;
* `Main.fluct_eps2` (Corollary 1.2): `|F − f(τ)/d²| ≤ 18.2ε² + (R′(τ) + K(τ)/16)/d³`.
All three are **proved** from the parts (glue). `b′ = 2.72 + 9.947 + 2.222 + 0.0023 + 0.5 = 15.3913 ≤ 15.4`
(the note: `9.946`, `15.391`); `15.4 + 2.72 ≤ 18.2`.
-/

open MeasureTheory Real Setting

noncomputable section

namespace FirstOrderTerm

/-- `log 16 < 2.7725887232` (from `Real.log_two_lt_d9`, `log 16 = 4 log 2`). -/
private lemma log16_bound : Real.log 16 < 2.7725887232 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h16, Real.log_pow]
  push_cast
  linarith

/-- `(1+y/2)² ≤ eʸ` for `y ≥ 0` (from `Real.add_one_le_exp` at `y/2`, squared). -/
private lemma exp_quadratic_lb {y : ℝ} (hy0 : 0 ≤ y) : (1 + y / 2) ^ 2 ≤ Real.exp y := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
  have h0 : (0 : ℝ) ≤ 1 + y / 2 := by linarith
  have hsq : (1 + y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have heq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by rw [sq, ← Real.exp_add]; ring_nf
  linarith [hsq, heq]

/-- `(1 + log d)² ≤ 0.89 d` for `d ≥ 16` (used in `absorb`; `(1+log 16)²/16 = 0.88953…`).
Writing `d = 16 eʸ` (`y = log d - log 16 ≥ 0`) and using `eʸ ≥ (1+y/2)²`, this reduces to the
quadratic `14.24(1+y/2)² - (1+log16+y)² = (14.24 - c²) + (14.24-2c)y + 2.56y² ≥ 0` (`c = 1+log16`),
whose coefficients are all positive by `log16_bound`. -/
private lemma log_sq_bound (d : ℝ) (hd : 16 ≤ d) : (1 + Real.log d) ^ 2 ≤ 0.89 * d := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hL16 : Real.log 16 ≤ Real.log d := (Real.log_le_log_iff (by norm_num) hd0).mpr hd
  set y := Real.log d - Real.log 16 with hy_def
  have hy0 : 0 ≤ y := by linarith
  have hey : Real.exp y = d / 16 := by
    rw [hy_def, Real.exp_sub, Real.exp_log hd0, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
  have hdy : (16 : ℝ) * Real.exp y = d := by rw [hey]; field_simp
  have hexpy : (1 + y / 2) ^ 2 ≤ Real.exp y := exp_quadratic_lb hy0
  have hc : Real.log 16 < 2.7725887232 := log16_bound
  have hld : Real.log d = Real.log 16 + y := by rw [hy_def]; ring
  rw [hld]
  set c := Real.log 16 with hc_def
  have hcnn : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hstep : (1 + (c + y)) ^ 2 ≤ 14.24 * (1 + y / 2) ^ 2 := by
    nlinarith [hc, hcnn, hy0, sq_nonneg y, mul_nonneg hy0 hy0, mul_nonneg hcnn hy0]
  have hstep2 : 14.24 * (1 + y / 2) ^ 2 ≤ 14.24 * Real.exp y := by nlinarith [hexpy]
  have hstep3 : 14.24 * Real.exp y = 0.89 * d := by rw [← hdy]; ring
  linarith

/-- AM–GM absorption of the `q`-linear errors -/
theorem absorb (d q ε τ : ℝ) (hd : 16 ≤ d) (hq : q ≤ ε) (hτ : 0 ≤ τ) :
    q * (τ / d ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ)) ≤ ε ^ 2 / 2 + 0.445 * Pt τ ^ 2 / d ^ 3 := by
  have hL0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  set L := Real.log d with hLdef
  -- τ(15.01+15.48L+0.51τ) ≤ P(τ)(1+L): coefficientwise, 15.01 ≤ 15.5, 15.48 ≤ 15.5.
  have hcond1 : τ * (15.01 + 15.48 * L + 0.51 * τ) ≤ Pt τ * (1 + L) := by
    unfold Pt
    nlinarith [mul_nonneg hτ hL0, mul_nonneg (mul_nonneg hτ hτ) hL0, hτ, hL0]
  set A := τ / d ^ 2 * (15.01 + 15.48 * L + 0.51 * τ) with hAdef
  set M := Pt τ * (1 + L) / d ^ 2 with hMdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hAM : A ≤ M := by
    rw [hAdef, hMdef, div_mul_eq_mul_div]
    gcongr
  have hA2M2 : A ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hA0 hAM 2
  -- M² ≤ 0.89·P(τ)²/d³, from log_sq_bound scaled by P(τ)² ≥ 0
  have hMsq : M ^ 2 ≤ 0.89 * Pt τ ^ 2 / d ^ 3 := by
    have hexpand : M ^ 2 = Pt τ ^ 2 * (1 + L) ^ 2 / d ^ 4 := by rw [hMdef]; field_simp
    rw [hexpand]
    have hrhs : 0.89 * Pt τ ^ 2 / d ^ 3 = Pt τ ^ 2 * (0.89 * d) / d ^ 4 := by field_simp
    rw [hrhs]
    have hlog := log_sq_bound d hd
    have : Pt τ ^ 2 * (1 + L) ^ 2 ≤ Pt τ ^ 2 * (0.89 * d) :=
      mul_le_mul_of_nonneg_left hlog (sq_nonneg (Pt τ))
    gcongr
  have hqA : q * A ≤ ε * A := mul_le_mul_of_nonneg_right hq hA0
  have hAMGM : ε * A ≤ ε ^ 2 / 2 + A ^ 2 / 2 := by nlinarith [sq_nonneg (ε - A)]
  have hfinal : 0.445 * Pt τ ^ 2 / d ^ 3 = 0.89 * Pt τ ^ 2 / d ^ 3 / 2 := by ring
  linarith [hfinal]

/-- the envelope `R′(τ) ≤ 490(1+τ)⁵` -/
theorem Rprime_le (τ : ℝ) (hτ : 0 ≤ τ) : Rprime τ ≤ 490 * (1 + τ) ^ 5 := by
  have hR := Coefficient.Rcoef_le τ hτ
  have hP0 : 0 ≤ Pt τ := by unfold Pt; positivity
  have hP : Pt τ ≤ 15.5 * (1 + τ) ^ 2 := by unfold Pt; nlinarith
  have hT : (1 : ℝ) ≤ 1 + τ := by linarith
  have h4 : (1 + τ) ^ 4 ≤ (1 + τ) ^ 5 := pow_le_pow_right₀ hT (by norm_num)
  have hP2 : Pt τ ^ 2 ≤ 240.25 * (1 + τ) ^ 4 := by
    have := pow_le_pow_left₀ hP0 hP 2
    nlinarith
  unfold Rprime
  nlinarith

end FirstOrderTerm

namespace Main

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- **Theorem 1** of rate_note3: second order in `1/d` with an `O(ε²)` error and the exact first-order term -/
theorem main_eps2 (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have hdR : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ := Rqc.PowerSums.κ_pos (by omega) _ hp2
  have hτ : 0 < τ := mul_pos hκ (by exact_mod_cast ht)
  set q := Coefficient.qq (stepC B) with hqdef
  have hqε : q ≤ ε := (div_le_iff₀ hp2).mpr (Rqc.PowerSums.abs_p3_le _)
  -- the parts
  have hdec := Coefficient.decomp2 B (by omega) hB t
  have hmom := Coefficient.mom_bound B hB htr hd hε hp2 t hτd
  have hreg := FirstOrderTerm.regroup_T B t
  have hmean := FirstOrderTerm.mean3 B hB htr hd hε hp2 t ht hτd
  have hcov := FirstOrderTerm.cov3 B hB htr hd hε hp2 t ht hτd
  have hdz := FirstOrderTerm.dz23 B hB htr hd hε hp2 t ht hτd
  have hcal := Coefficient.calTB_eq d τ
  have hvar := Coefficient.varZ_VB B hB htr hd hε hp2 t ht hτd
  have hVB := Coefficient.VB_bound d hd τ hτ hτd
  have hcovB := Coefficient.covB_bound d hd τ hτ hτd
  have hdzB := Coefficient.dz2B_bound d hd τ hτ hτd
  have hEM := Coefficient.EDEM_bound d hd τ hτ
  have hg := Coefficient.g_eq τ
  have hf := Coefficient.ffun_eq τ hτ.ne'
  have hab := FirstOrderTerm.absorb d q ε τ hdR hqε hτ.le
  have hqs : FirstOrderTerm.qs (stepC B) = qs := rfl
  rw [hqs] at hmean
  -- names
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t)
  set L := ∫ U, Real.log (Walk.Z B t U) ∂Walk.P t
  set V := ∫ U, (Walk.Z B t U - 1) ^ 2 ∂Walk.P t
  set Gc := ∫ U, Walk.Dhat B t U / Walk.Z B t U * (Walk.Z B t U - 1) ^ 3 ∂Walk.P t
  set VB := Coefficient.VBf d (τ / d)
  set EM := EulerMaclaurin.EDEM τ d
  set CB := Covariance.covB d τ
  set DZ := Coefficient.dz2B d τ
  set Dτ := EulerMaclaurin.D τ
  set δ := EulerMaclaurin.δD τ
  set cf := Coefficient.cfun τ
  set a0 := FirstOrderTerm.dT0 B t
  set a1 := FirstOrderTerm.dZ2 B t
  set a2 := FirstOrderTerm.dCov B t
  set Φ := FirstOrderTerm.Phi τ d
  have ha0 : a0 = ∫ U, Walk.Dhat B t U ∂(Walk.P t) - EM := rfl
  -- the identity (eq. (err))
  have key : ES - (log d - Dτ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2)
      = -((V - VB) / 2) - (VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) / 2 - (a0 - qs * Φ) - a1 + a2
        - (EM - Dτ - δ / (d : ℝ) ^ 2) + (CB - cf / (d : ℝ) ^ 2)
        - (DZ - τ ^ 2 * Dτ / (2 * (d : ℝ) ^ 2)) + (L + V / 2) + Gc := by
    rw [hg, hf]
    have hES : ES = log d + (L - (a0 + a1 - a2 + (EM - CB + DZ)) + Gc) := by
      rw [← hcal, ← hreg]; linarith
    rw [hES]
    field_simp
    ring
  rw [key]
  have hmean' : |a0 - qs * Φ| ≤ 2.72 * ε ^ 2 := by rw [ha0]; exact hmean
  have b1 : |(V - VB) / 2| ≤ 0.0023 * ε ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have b2 : |(VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) / 2| ≤ 0.084 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc |VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)| ≤ 0.168 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 := hVB
      _ = 0.084 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 * 2 := by ring
  have hmom' : |L + V / 2| + |Gc| ≤ Coefficient.Rm τ / (d : ℝ) ^ 3 := hmom
  have tri : ∀ a b c e f g h i j k : ℝ,
      |-a - b - c - e + f - g + h - i + j + k|
        ≤ |a| + |b| + |c| + |e| + |f| + |g| + |h| + |i| + |j| + |k| := by
    intro a b c e f g h i j k
    have := abs_add_le (-a - b - c - e + f - g + h - i + j) k
    have := abs_add_le (-a - b - c - e + f - g + h - i) j
    have := abs_sub (-a - b - c - e + f - g + h) i
    have := abs_add_le (-a - b - c - e + f - g) h
    have := abs_sub (-a - b - c - e + f) g
    have := abs_add_le (-a - b - c - e) f
    have := abs_sub (-a - b - c) e
    have := abs_sub (-a - b) c
    have := abs_sub (-a) b
    have := abs_neg a
    linarith
  have h10 := tri ((V - VB) / 2) ((VB - τ ^ 2 / (2 * (d : ℝ) ^ 2)) / 2) (a0 - qs * Φ) a1 a2
    (EM - Dτ - δ / (d : ℝ) ^ 2) (CB - cf / (d : ℝ) ^ 2) (DZ - τ ^ 2 * Dτ / (2 * (d : ℝ) ^ 2))
    (L + V / 2) Gc
  have hR : FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3
      = 0.084 * (1 + τ) ^ 3 / (d : ℝ) ^ 3 + EulerMaclaurin.K τ / (16 * (d : ℝ) ^ 3)
        + ((0.168 * Coefficient.ellT τ + 1.314) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
        + ((0.467 * Coefficient.ellT τ + 2.526) * (1 + τ) ^ 3 + τ ^ 3 / 2) / (d : ℝ) ^ 3
        + Coefficient.Rm τ / (d : ℝ) ^ 3 + 0.445 * FirstOrderTerm.Pt τ ^ 2 / (d : ℝ) ^ 3 := by
    unfold FirstOrderTerm.Rprime Coefficient.Rcoef; field_simp; ring
  have hqq : q * (τ / (d : ℝ) ^ 2 * (15.01 + 15.48 * Real.log d + 0.51 * τ))
      = τ * q / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ)
        + τ * q / (d : ℝ) ^ 2 * (12.08 + 13.12 * Real.log d) := by ring
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  have hcov' : |a2| ≤ τ * q / (d : ℝ) ^ 2 * (2.93 + 2.36 * Real.log d + 0.51 * τ) + 2.222 * ε ^ 2 := hcov
  have hdz' : |a1| ≤ τ * q / (d : ℝ) ^ 2 * (12.08 + 13.12 * Real.log d) + 9.947 * ε ^ 2 := hdz
  linarith

/-- **Theorem 1** of rate_note3 with the envelope `R′(τ) ≤ 490(1+τ)⁵` -/
theorem main_eps2_envelope (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    let qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
    |∫ U, Fluct.S B t U ∂(Walk.P t)
        - (log d - EulerMaclaurin.D τ - qs * FirstOrderTerm.Phi τ d + Coefficient.g τ / (d : ℝ) ^ 2)|
      ≤ 15.4 * ε ^ 2 + 490 * (1 + τ) ^ 5 / (d : ℝ) ^ 3 := by
  intro ε τ qs
  have h := main_eps2 B hB htr hd hε hp2 t ht hτd
  simp only at h
  have hτ0 : 0 ≤ τ := mul_nonneg (Rqc.PowerSums.κ_pos (by omega) _ hp2).le (Nat.cast_nonneg t)
  have hR := FirstOrderTerm.Rprime_le τ hτ0
  have := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 3)
  linarith

/-- **Corollary 1.2** of rate_note3: `|F − f(τ)/d²| ≤ 18.2ε² + (R′(τ) + K(τ)/16)/d³`, no `p₃`-term -/
theorem fluct_eps2 (hB : IsUnit B.det) (htr : (stepMat B).trace.re = d) (hd : 16 ≤ d)
    (hε : Rqc.PowerSums.ε (stepC B) ≤ 1 / 33) (hp2 : 0 < Rqc.PowerSums.p (stepC B) 2) (t : ℕ) (ht : 1 ≤ t)
    (hτd : Rqc.PowerSums.κ d (stepC B) * t ≤ (d : ℝ) / 8) :
    let ε := Rqc.PowerSums.ε (stepC B)
    let τ := Rqc.PowerSums.κ d (stepC B) * t
    |∫ U, Fluct.S B t U ∂(Walk.P t) - (log d - ∫ U, Walk.Dhat B t U ∂(Walk.P t))
        - Coefficient.ffun τ / (d : ℝ) ^ 2|
      ≤ 18.2 * ε ^ 2 + (FirstOrderTerm.Rprime τ + EulerMaclaurin.K τ / 16) / (d : ℝ) ^ 3 := by
  intro ε τ
  have h1 := main_eps2 B hB htr hd hε hp2 t ht hτd
  simp only at h1
  have hτ : 0 < τ := mul_pos (Rqc.PowerSums.κ_pos (by omega) _ hp2) (by exact_mod_cast ht)
  have h2 := Coefficient.EDEM_bound d hd τ hτ
  have h3 := FirstOrderTerm.mean3 B hB htr hd hε hp2 t ht hτd
  have hqs : FirstOrderTerm.qs (stepC B) = Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2 := rfl
  rw [hqs] at h3
  have hg := Coefficient.g_eq τ
  set ES := ∫ U, Fluct.S B t U ∂(Walk.P t)
  set ED := ∫ U, Walk.Dhat B t U ∂(Walk.P t)
  set EM := EulerMaclaurin.EDEM τ d
  set Φ := FirstOrderTerm.Phi τ d
  set qs := Rqc.PowerSums.p (stepC B) 3 / Rqc.PowerSums.p (stepC B) 2
  have key : ES - (log d - ED) - Coefficient.ffun τ / (d : ℝ) ^ 2
      = (ES - (log d - EulerMaclaurin.D τ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2))
        + (EM - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2) + (ED - EM - qs * Φ) := by
    rw [hg]; ring
  rw [key]
  have t3 := abs_add_le (ES - (log d - EulerMaclaurin.D τ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2)
    + (EM - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2)) (ED - EM - qs * Φ)
  have t2 := abs_add_le (ES - (log d - EulerMaclaurin.D τ - qs * Φ + Coefficient.g τ / (d : ℝ) ^ 2))
    (EM - EulerMaclaurin.D τ - EulerMaclaurin.δD τ / (d : ℝ) ^ 2)
  have hsplit : (FirstOrderTerm.Rprime τ + EulerMaclaurin.K τ / 16) / (d : ℝ) ^ 3
      = FirstOrderTerm.Rprime τ / (d : ℝ) ^ 3 + EulerMaclaurin.K τ / (16 * (d : ℝ) ^ 3) := by
    field_simp
  have he2 : 0 ≤ ε ^ 2 := sq_nonneg _
  linarith

end Main
