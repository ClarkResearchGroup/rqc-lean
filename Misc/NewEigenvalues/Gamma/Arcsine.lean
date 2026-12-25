import Mathlib
import Misc.NewEigenvalues.Gamma.Statement

/-!
# Arcsine moments, the A-symbol and the coth bound (note §6.1)

Proves `ArcsineMoment`, `ArcsineMomentReal`, `ArcsineMass`, `ArcsineMean`, `ASymbol`,
`ASymbolImag`, `ASymbolZero`, `CothBound`, `ASymbolBound` and `ASymbolSup` of
`Misc/NewEigenvalues/Gamma/Statement.lean`.
-/

open MeasureTheory Real Complex

noncomputable section

namespace NewEigenvalues

private lemma integrand_eq (c : ℂ) {g : ℝ} (hg : g ∈ Set.Ioo (0 : ℝ) 1) :
    (g : ℂ) ^ c * (arcsineDensity g : ℂ) =
      (1 / (π : ℂ)) * ((g : ℂ) ^ (c + 1 / 2 - 1) * (1 - (g : ℂ)) ^ ((1 / 2 : ℂ) - 1)) := by
  obtain ⟨h0, h1⟩ := hg
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1g : 0 < 1 - g := by linarith
  have hs : Real.sqrt (g * (1 - g)) = Real.sqrt g * Real.sqrt (1 - g) := Real.sqrt_mul h0.le _
  have e1 : (Real.sqrt g : ℂ) = (g : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h0.le]; push_cast; rfl
  have e2 : (Real.sqrt (1 - g) : ℂ) = (1 - (g : ℂ)) ^ (1 / 2 : ℂ) := by
    have h : ((1 - g : ℝ) : ℂ) = 1 - (g : ℂ) := by push_cast; ring
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h1g.le, h]; push_cast; rfl
  have h1g' : (1 - (g : ℂ)) ≠ 0 := by
    have h : ((1 - g : ℝ) : ℂ) = 1 - (g : ℂ) := by push_cast; ring
    rw [← h]; exact_mod_cast h1g.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold arcsineDensity
  rw [hs]
  push_cast
  rw [e1, e2]
  have a1 : (g : ℂ) ^ (c + 1 / 2 - 1) = (g : ℂ) ^ c * (g : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [← Complex.cpow_add _ _ hg0]; ring_nf
  have a2 : (1 - (g : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (1 - (g : ℂ)) ^ (-(1 / 2 : ℂ)) := by ring_nf
  rw [a1, a2, Complex.cpow_neg, Complex.cpow_neg]
  field_simp

private lemma gamma_half : Complex.Gamma (1 / 2) = (Real.sqrt π : ℂ) := by
  have := Complex.Gamma_ofReal (1 / 2)
  push_cast at this
  rw [this, Real.Gamma_one_half_eq]

private lemma sqrt_pi_sq : ((Real.sqrt π : ℂ)) ^ 2 = (π : ℂ) := by
  exact_mod_cast Real.sq_sqrt Real.pi_pos.le

theorem arcsineMoment : ArcsineMoment := by
  intro c hc
  have hI : ∫ g in (0 : ℝ)..1, (g : ℂ) ^ c * (arcsineDensity g : ℂ) =
      (1 / (π : ℂ)) * Complex.betaIntegral (c + 1 / 2) (1 / 2) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun g hg => integrand_eq c hg)
  have h1 : 0 < (c + 1 / 2).re := by simp; linarith
  have h2 : 0 < ((1 : ℂ) / 2).re := by simp
  have key := Complex.Gamma_mul_Gamma_eq_betaIntegral h1 h2
  have hc1 : c + 1 / 2 + 1 / 2 = c + 1 := by ring
  rw [hc1, gamma_half] at key
  have hne : Complex.Gamma (c + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hB : Complex.betaIntegral (c + 1 / 2) (1 / 2) =
      Complex.Gamma (c + 1 / 2) * (Real.sqrt π : ℂ) / Complex.Gamma (c + 1) := by
    rw [eq_div_iff hne]; linear_combination -key
  rw [hI, hB, ← sqrt_pi_sq]
  field_simp

theorem arcsineMomentReal : ArcsineMomentReal := by
  intro c hc
  have h := arcsineMoment (c : ℂ) (by simpa using hc)
  have e : ∀ g ∈ Set.uIcc (0 : ℝ) 1,
      (g : ℂ) ^ (c : ℂ) * (arcsineDensity g : ℂ) = ((g ^ c * arcsineDensity g : ℝ) : ℂ) := by
    intro g hg
    rw [Set.uIcc_of_le zero_le_one] at hg
    push_cast
    rw [Complex.ofReal_cpow hg.1]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_ofReal] at h
  have e2 : (c : ℂ) + 1 / 2 = ((c + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : (c : ℂ) + 1 = ((c + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e2, e3, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  exact_mod_cast h

theorem arcsineMass : ArcsineMass := by
  have h := arcsineMomentReal 0 (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one] at h
  unfold ArcsineMass
  rw [h]
  have : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

theorem arcsineMean : ArcsineMean := by
  have h := arcsineMomentReal 1 (by norm_num)
  simp only [Real.rpow_one] at h
  unfold ArcsineMean
  rw [h]
  have e : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by ring
  rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show (1 : ℝ) + 1 = 1 + 1 from rfl, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  have : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

private lemma sin_ne (q : ℂ) (hq : |q.re| < 1 / 2) (hq0 : q ≠ 0) : Complex.sin (π * q) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : q = k := by
    apply mul_left_cancel₀ hpi; rw [hk]; ring
  apply hq0
  have hre : q.re = k := by rw [this]; simp
  rw [hre] at hq
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 / 2 := lt_of_le_of_lt (le_abs_self _) hq
    have h2 : -(k : ℝ) < 1 / 2 := lt_of_le_of_lt (neg_le_abs _) hq
    have h3 : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    have h4 : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    omega
  rw [this, hk0]; simp

private lemma cos_ne (q : ℂ) (hq : |q.re| < 1 / 2) : Complex.cos (π * q) ≠ 0 := by
  intro h
  rw [Complex.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : q = (2 * k + 1) / 2 := by
    apply mul_left_cancel₀ hpi; rw [hk]; ring
  have hre : q.re = (2 * k + 1) / 2 := by
    rw [this]; simp
  rw [hre] at hq
  have h1 : (2 * (k : ℝ) + 1) / 2 < 1 / 2 := lt_of_le_of_lt (le_abs_self _) hq
  have h2 : -((2 * (k : ℝ) + 1) / 2) < 1 / 2 := lt_of_le_of_lt (neg_le_abs _) hq
  have h3 : (k : ℝ) < 0 := by linarith
  have h4 : (-1 : ℝ) < k := by linarith
  have h3' : k < 0 := by exact_mod_cast h3
  have h4' : -1 < k := by exact_mod_cast h4
  omega

theorem aSymbol : ASymbol := by
  intro q hq hq0
  have hre1 := (abs_lt.1 hq).1
  have hre2 := (abs_lt.1 hq).2
  have m1 := arcsineMoment (1 / 2 - q) (by simp; linarith)
  have m2 := arcsineMoment (1 / 2 + q) (by simp; linarith)
  rw [show (1 / 2 - q + 1 / 2 : ℂ) = 1 - q by ring,
    show (1 / 2 - q + 1 : ℂ) = 3 / 2 - q by ring] at m1
  rw [show (1 / 2 + q + 1 / 2 : ℂ) = 1 + q by ring,
    show (1 / 2 + q + 1 : ℂ) = 3 / 2 + q by ring] at m2
  unfold mA
  rw [m1, m2]
  have hs := sin_ne q hq hq0
  have hc := cos_ne q hq
  have hA : Complex.Gamma (1 + q) = q * Complex.Gamma q := by
    rw [add_comm, Complex.Gamma_add_one q hq0]
  have hp : (1 / 2 + q : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hm : (1 / 2 - q : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hB : Complex.Gamma (3 / 2 + q) = (1 / 2 + q) * Complex.Gamma (1 / 2 + q) := by
    rw [show (3 / 2 + q : ℂ) = (1 / 2 + q) + 1 by ring, Complex.Gamma_add_one _ hp]
  have hC : Complex.Gamma (3 / 2 - q) = (1 / 2 - q) * Complex.Gamma (1 / 2 - q) := by
    rw [show (3 / 2 - q : ℂ) = (1 / 2 - q) + 1 by ring, Complex.Gamma_add_one _ hm]
  have hD := Complex.Gamma_mul_Gamma_one_sub q
  have hE := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + q)
  rw [show (1 - (1 / 2 + q) : ℂ) = 1 / 2 - q by ring,
    show (π : ℂ) * (1 / 2 + q) = π * q + π / 2 by ring, Complex.sin_add_pi_div_two] at hE
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have huv : Complex.Gamma (1 / 2 + q) * Complex.Gamma (1 / 2 - q) ≠ 0 := by
    rw [hE]; exact div_ne_zero hpi hc
  have hu : Complex.Gamma (1 / 2 + q) ≠ 0 := left_ne_zero_of_mul huv
  have hv : Complex.Gamma (1 / 2 - q) ≠ 0 := right_ne_zero_of_mul huv
  have hq4 : (1 / 4 - q ^ 2 : ℂ) = (1 / 2 - q) * (1 / 2 + q) := by ring
  have hq4' : (1 / 4 - q ^ 2 : ℂ) ≠ 0 := by rw [hq4]; exact mul_ne_zero hm hp
  rw [hA, hB, hC, Complex.cot_eq_cos_div_sin]
  have : Complex.Gamma (1 - q) / ((Real.sqrt π : ℂ) * ((1 / 2 - q) * Complex.Gamma (1 / 2 - q))) *
      (q * Complex.Gamma q / ((Real.sqrt π : ℂ) * ((1 / 2 + q) * Complex.Gamma (1 / 2 + q)))) =
      q / (π * ((1 / 2 - q) * (1 / 2 + q))) *
        ((Complex.Gamma q * Complex.Gamma (1 - q)) /
          (Complex.Gamma (1 / 2 + q) * Complex.Gamma (1 / 2 - q))) := by
    have := sqrt_pi_sq
    rw [← this]
    field_simp
  rw [this, hD, hE, hq4]
  field_simp

theorem aSymbolImag : ASymbolImag := by
  intro y hy
  have hq : |((y : ℂ) * Complex.I).re| < 1 / 2 := by simp
  have hq0 : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hy) Complex.I_ne_zero
  rw [aSymbol _ hq hq0, Complex.cot_eq_cos_div_sin]
  have e : (π : ℂ) * ((y : ℂ) * Complex.I) = ((π * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hden : (1 / 4 - ((y : ℂ) * Complex.I) ^ 2) = ((y : ℂ) ^ 2 + 1 / 4) := by
    rw [mul_pow, Complex.I_sq]; ring
  have hsh : Real.sinh (π * y) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero hy
  have hsh' : Complex.sinh ((π : ℂ) * (y : ℂ)) ≠ 0 := by
    have := Complex.ofReal_ne_zero.2 hsh
    push_cast at this; exact this
  have hy2 : ((y : ℂ) ^ 2 + 1 / 4) ≠ 0 := by
    have h := Complex.ofReal_ne_zero.2 (by positivity : (y ^ 2 + 1 / 4 : ℝ) ≠ 0)
    push_cast at h; exact h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [e, Complex.cos_mul_I, Complex.sin_mul_I, hden]
  push_cast
  field_simp

theorem aSymbolZero : ASymbolZero := by
  have m := arcsineMoment (1 / 2) (by norm_num)
  unfold ASymbolZero mA
  simp only [sub_zero, add_zero]
  rw [m]
  have h1 : Complex.Gamma (1 / 2 + 1 / 2) = 1 := by rw [add_halves]; exact Complex.Gamma_one
  have h2 : Complex.Gamma (1 / 2 + 1) = (Real.sqrt π : ℂ) / 2 := by
    rw [Complex.Gamma_add_one _ (by norm_num), gamma_half]; ring
  rw [h1, h2]
  have hs : (Real.sqrt π : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← sqrt_pi_sq]
  field_simp
  norm_num

private lemma mono_of_deriv (f f' : ℝ → ℝ) (hd : ∀ z, HasDerivAt f (f' z) z)
    (hnn : ∀ z, 0 < z → 0 ≤ f' z) (z : ℝ) (hz : 0 ≤ z) : f 0 ≤ f z := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]; exact hnn x hx
  exact hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz

private lemma sinh_le_mul_cosh (z : ℝ) (hz : 0 ≤ z) : Real.sinh z ≤ z * Real.cosh z := by
  have := mono_of_deriv (fun z => z * Real.cosh z - Real.sinh z) (fun z => z * Real.sinh z)
    (by
      intro z
      have := ((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
      exact this.congr_deriv (by ring)) (fun z hz => mul_nonneg hz.le (Real.sinh_nonneg_iff.2 hz.le)) z hz
  simp at this
  linarith

theorem cothBound : CothBound := by
  intro z hz
  have hf := mono_of_deriv (fun z => (1 + z ^ 2 / 3) * Real.sinh z - z * Real.cosh z)
    (fun z => z / 3 * (z * Real.cosh z - Real.sinh z))
    (by
      intro z
      have h1 : HasDerivAt (fun z : ℝ => 1 + z ^ 2 / 3) (2 * z / 3) z := by
        have := ((hasDerivAt_pow 2 z).div_const 3).const_add 1
        exact this.congr_deriv (by norm_num)
      have := (h1.mul (Real.hasDerivAt_sinh z)).sub
        ((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z))
      exact this.congr_deriv (by ring))
    (fun z hz => mul_nonneg (by positivity) (by linarith [sinh_le_mul_cosh z hz.le]))
    z hz.le
  simp at hf
  have hsh : 0 < Real.sinh z := Real.sinh_pos_iff.2 hz
  rw [div_le_iff₀ hsh]
  have e : (1 / z + z / 3) * Real.sinh z = (1 + z ^ 2 / 3) * Real.sinh z / z := by
    field_simp
  rw [e, le_div_iff₀ hz]
  linarith

private lemma pi_sq_le : π ^ 2 ≤ 12 := by
  have := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith only [this, h0]

private lemma bound_pos (y : ℝ) (hy : 0 < y) :
    y * Real.cosh (π * y) / Real.sinh (π * y) / (y ^ 2 + 1 / 4) ≤ 4 / π := by
  have hpi := Real.pi_pos
  have hw := cothBound (π * y) (by positivity)
  have h2 : y * (Real.cosh (π * y) / Real.sinh (π * y)) ≤ 1 / π + π * y ^ 2 / 3 := by
    calc y * (Real.cosh (π * y) / Real.sinh (π * y))
        ≤ y * (1 / (π * y) + π * y / 3) := mul_le_mul_of_nonneg_left hw hy.le
      _ = 1 / π + π * y ^ 2 / 3 := by field_simp
  rw [mul_div_assoc, div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  rw [← sub_nonneg]
  have : 4 / π * (y ^ 2 + 1 / 4) - (1 / π + π * y ^ 2 / 3) = y ^ 2 * (12 - π ^ 2) / (3 * π) := by
    field_simp; ring
  rw [this]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [pi_sq_le])) (by positivity)

theorem aSymbolBound : ASymbolBound := by
  intro y hy
  rcases lt_or_gt_of_ne hy with h | h
  · have := bound_pos (-y) (by linarith)
    rwa [mul_neg, Real.cosh_neg, Real.sinh_neg, neg_mul, neg_div_neg_eq, neg_sq] at this
  · exact bound_pos y h

theorem aSymbolSup : ASymbolSup := by
  have hpi := Real.pi_pos
  have h0 : ‖mA 0‖ = 4 / π ^ 2 := by
    have h : mA 0 = ((4 / π ^ 2 : ℝ) : ℂ) := by
      have := aSymbolZero
      unfold ASymbolZero at this
      rw [this]; push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨fun y => ?_, ?_⟩
  · by_cases hy : y = 0
    · have : ((y : ℂ) * Complex.I) = 0 := by simp [hy]
      rw [this, h0]
      apply le_of_eq; field_simp
    · have h := aSymbolImag y hy
      rw [h, Complex.norm_real]
      have hpos : 0 ≤ y * Real.cosh (π * y) / Real.sinh (π * y) := by
        rcases lt_or_gt_of_ne hy with hneg | hp
        · have : Real.sinh (π * y) < 0 := Real.sinh_neg_iff.2 (by nlinarith)
          exact div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le
            (Real.cosh_pos _).le) this.le
        · exact div_nonneg (mul_nonneg hp.le (Real.cosh_pos _).le)
            (Real.sinh_nonneg_iff.2 (by positivity))
      have hb := aSymbolBound y hy
      rw [Real.norm_of_nonneg (by positivity)]
      have hy2 : 0 < y ^ 2 + 1 / 4 := by positivity
      rw [div_div, ← div_div] at *
      have : y * Real.cosh (π * y) / Real.sinh (π * y) / (π * (y ^ 2 + 1 / 4)) =
          (y * Real.cosh (π * y) / Real.sinh (π * y) / (y ^ 2 + 1 / 4)) / π := by
        field_simp
      rw [this]
      calc 3 * π ^ 2 / 4 * (y * Real.cosh (π * y) / Real.sinh (π * y) / (y ^ 2 + 1 / 4) / π)
          ≤ 3 * π ^ 2 / 4 * (4 / π / π) := by gcongr
        _ = 3 := by field_simp
  · rw [h0]; field_simp

end NewEigenvalues
