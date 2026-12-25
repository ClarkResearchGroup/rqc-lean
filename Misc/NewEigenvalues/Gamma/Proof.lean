import Mathlib
import Misc.NewEigenvalues.Gamma.Statement

/-!
# Gamma-function identities and Beta integrals (note §6.1, §5.5): proofs

Proves, from `Misc/NewEigenvalues/Gamma/Statement.lean`:

* `gammaIdentity`, `gammaIdentityCenter`, `tanRatioGt`, `cornerMassGe` (Prop. 6.1),
* `betaUnit`, `betaHalfLine`, `cornerMass` (the Beta integrals of Thm. 5.8(b), step 4, and the
  corner mass `m(p)` of §5.5).
-/

open MeasureTheory Real Complex

noncomputable section

namespace NewEigenvalues

/-- The unit-interval Beta integral over the reals, from Mathlib's complex `betaIntegral`. -/
theorem integral_beta_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) = betaR a b := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa)
  have h2 : (∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) =
      Complex.betaIntegral a b := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    push_cast
    rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast
    ring
  have e : ((a : ℂ) + b) = ((a + b : ℝ) : ℂ) := by push_cast; rfl
  rw [← Complex.ofReal_inj, h2, h]
  simp only [betaR, e, Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul]

theorem betaUnit : BetaUnit := by
  intro p hp
  have := integral_beta_unit (a := 2 - p) (b := 1 / 2) (by linarith) (by norm_num)
  rw [← this]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [show 2 - p - 1 = 1 - p by ring, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]

/-- Pointwise identity for the substitution `l = c t / (1 - t)`. -/
theorem halfLine_pointwise {c p t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (hu : 0 < 1 - t) :
    |c / (1 - t) ^ 2| • ((c * t / (1 - t)) ^ (-(1 / 2 : ℝ)) *
      (c * t / (1 - t) + c) ^ (1 / 2 - p)) =
    c ^ (1 - p) * (t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (p - 1 - 1)) := by
  have hsum : c * t / (1 - t) + c = c / (1 - t) := by field_simp; ring
  have A : (c * t / (1 - t)) ^ (-(1 / 2 : ℝ)) =
      c ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow (by positivity) hu.le, Real.mul_rpow hc.le ht0.le, div_eq_mul_inv,
      Real.rpow_neg hu.le, inv_inv]
  have B : (c / (1 - t)) ^ (1 / 2 - p) = c ^ (1 / 2 - p) * (1 - t) ^ (p - 1 / 2) := by
    rw [Real.div_rpow hc.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_sub]
  have C : c ^ (1 - p) = c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 - p) * c := by
    conv_lhs => rw [show 1 - p = (-(1 / 2 : ℝ) + (1 / 2 - p)) + 1 by ring]
    rw [Real.rpow_add hc, Real.rpow_one, Real.rpow_add hc]
  have D : t ^ (1 / 2 - 1 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by norm_num
  have E : (1 - t) ^ (p - 1 - 1) = (1 - t) ^ (1 / 2 : ℝ) * (1 - t) ^ (p - 1 / 2) *
      ((1 - t) ^ 2)⁻¹ := by
    rw [← Real.rpow_add hu, ← Real.rpow_natCast, ← Real.rpow_neg hu.le, ← Real.rpow_add hu]
    congr 1
    push_cast
    ring
  rw [smul_eq_mul, abs_of_pos (by positivity), hsum, A, B, C, D, E]
  ring

/-- Substitution `l = c t / (1 - t)` on the half-line. -/
theorem betaHalfLine : BetaHalfLine := by
  intro c p hc hp
  set f : ℝ → ℝ := fun t => c * t / (1 - t) with hf
  set f' : ℝ → ℝ := fun t => c / (1 - t) ^ 2 with hf'
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Ioo 0 1) t := by
    intro t ht
    have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
    have h := ((hasDerivAt_id' t).const_mul c).div ((hasDerivAt_id' t).const_sub 1) h1
    have h' : HasDerivAt f ((c * 1 * (1 - t) - c * t * (-1)) / (1 - t) ^ 2) t := h
    refine (h'.congr_deriv ?_).hasDerivWithinAt
    simp only [hf']
    ring
  have hinj : Set.InjOn f (Set.Ioo 0 1) := by
    intro s hs t ht hst
    simp only [hf] at hst
    have hs1 : (1 - s) ≠ 0 := by linarith [hs.2]
    have ht1 : (1 - t) ≠ 0 := by linarith [ht.2]
    field_simp at hst
    linarith
  have himg : f '' Set.Ioo 0 1 = Set.Ioi 0 := by
    ext l
    constructor
    · rintro ⟨t, ht, rfl⟩
      have : 0 < 1 - t := by linarith [ht.2]
      exact div_pos (mul_pos hc ht.1) this
    · intro hl
      have hl : 0 < l := hl
      refine ⟨l / (l + c), ⟨div_pos hl (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · simp only [hf]
        have : 1 - l / (l + c) = c / (l + c) := by field_simp; ring
        rw [this]
        field_simp
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun l : ℝ => l ^ (-(1 / 2 : ℝ)) * (l + c) ^ (1 / 2 - p))
  rw [himg] at key
  rw [key]
  have hb := integral_beta_unit (a := 1 / 2) (b := p - 1) (by norm_num) (by linarith)
  rw [← hb, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact halfLine_pointwise hc ht.1 (by linarith [ht.2])

theorem cornerMass : CornerMass := by
  intro p hp1 hp2
  have inner : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∫ β in Set.Ioi (0 : ℝ), cornerDensity β x * (β + x) ^ (-p) =
        3 / 4 * betaR (1 / 2) (p - 1) * (x ^ (1 - p) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    have pt : ∀ β ∈ Set.Ioi (0 : ℝ), cornerDensity β x * (β + x) ^ (-p) =
        3 / 4 * (1 - x) ^ (-(1 / 2 : ℝ)) * (β ^ (-(1 / 2 : ℝ)) * (β + x) ^ (1 / 2 - p)) := by
      intro β hβ
      have hβ : 0 < β := hβ
      have hy : 0 < β + x := by linarith [hx.1]
      unfold cornerDensity
      rw [Real.sqrt_eq_rpow, Real.div_rpow hy.le hβ.le, Real.rpow_neg hβ.le,
        show 1 / 2 - p = 1 / 2 + -p by ring, Real.rpow_add hy]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi pt, integral_const_mul, betaHalfLine x p hx.1 hp1]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo inner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, betaUnit p hp2]

theorem gammaIdentityCenter : GammaIdentityCenter := by
  unfold GammaIdentityCenter
  have h : betaR (1 / 2) (1 / 2) = π := by
    unfold betaR
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one,
      div_one]
    exact Real.mul_self_sqrt pi_pos.le
  rw [h]
  ring

theorem tanRatioGt : TanRatioGt := by
  intro q hq hq2
  obtain ⟨h1, h2⟩ := abs_lt.1 hq2
  rcases lt_or_gt_of_ne hq with h | h
  · rw [lt_div_iff_of_neg h]
    have := Real.lt_tan (x := π * -q) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [mul_neg, Real.tan_neg] at this
    linarith
  · rw [lt_div_iff₀ h]
    have := Real.lt_tan (x := π * q) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    linarith

theorem gammaIdentity : GammaIdentity := by
  intro p hp1 hp2 hp3
  have hq0 : p - 3 / 2 ≠ 0 := sub_ne_zero.2 hp3
  have hpi := pi_pos
  have hm1 : 0 < π * (p - 1) := mul_pos hpi (by linarith)
  have hm2 : 0 < π * (2 - p) := mul_pos hpi (by linarith)
  have hcos : 0 < Real.cos (π * (p - 3 / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hsin : Real.sin (π * (p - 3 / 2)) ≠ 0 := by
    rcases lt_or_gt_of_ne hq0 with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi (x := -(π * (p - 3 / 2)))
        (by nlinarith) (by nlinarith)
      rw [Real.sin_neg] at this
      exact (by linarith : Real.sin (π * (p - 3 / 2)) < 0).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
  have hG : Real.Gamma (p - 1) * Real.Gamma (2 - p) = π / Real.cos (π * (p - 3 / 2)) := by
    have := Real.Gamma_mul_Gamma_one_sub (p - 1)
    rw [show 1 - (p - 1) = 2 - p by ring,
      show π * (p - 1) = π * (p - 3 / 2) + π / 2 by ring, Real.sin_add_pi_div_two] at this
    exact this
  have hH : Real.Gamma (p - 1 / 2) * Real.Gamma (3 / 2 - p) =
      π / -Real.sin (π * (p - 3 / 2)) := by
    have := Real.Gamma_mul_Gamma_one_sub (p - 1 / 2)
    rw [show 1 - (p - 1 / 2) = 3 / 2 - p by ring,
      show π * (p - 1 / 2) = π * (p - 3 / 2) + π by ring, Real.sin_add_pi] at this
    exact this
  have h5 : Real.Gamma (5 / 2 - p) = (3 / 2 - p) * Real.Gamma (3 / 2 - p) := by
    have := Real.Gamma_add_one (s := 3 / 2 - p) (by intro h; apply hq0; linarith)
    rw [show 3 / 2 - p + 1 = 5 / 2 - p by ring] at this
    exact this
  have hH1 : Real.Gamma (p - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hH2 : Real.Gamma (3 / 2 - p) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h5
    exact (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 5 / 2 - p)).ne' h5
  have hsq : √π * √π = π := Real.mul_self_sqrt hpi.le
  have h32 : (3 / 2 - p) ≠ 0 := by intro h; apply hq0; linarith
  unfold betaR
  rw [show 1 / 2 + (p - 1) = p - 1 / 2 by ring, show 2 - p + 1 / 2 = 5 / 2 - p by ring,
    Real.Gamma_one_half_eq, h5]
  have step : 3 / 4 * (√π * Real.Gamma (p - 1) / Real.Gamma (p - 1 / 2)) *
      (Real.Gamma (2 - p) * √π / ((3 / 2 - p) * Real.Gamma (3 / 2 - p))) =
      3 / 4 * (√π * √π) * (Real.Gamma (p - 1) * Real.Gamma (2 - p)) /
        ((3 / 2 - p) * (Real.Gamma (p - 1 / 2) * Real.Gamma (3 / 2 - p))) := by
    field_simp
  rw [step, hsq, hG, hH, Real.tan_eq_sin_div_cos, show 3 / 2 - p = -(p - 3 / 2) by ring]
  have hcos' : Real.cos (π * (p - 3 / 2)) ≠ 0 := hcos.ne'
  field_simp

theorem cornerMassGe : CornerMassGe := by
  intro p hp1 hp2
  by_cases hp : p = 3 / 2
  · subst hp
    have := gammaIdentityCenter
    unfold GammaIdentityCenter at this
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, this]
    exact ⟨le_refl _, by simp⟩
  · have hid := gammaIdentity p hp1 hp2 hp
    have hq : |p - 3 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hgt := tanRatioGt (p - 3 / 2) (sub_ne_zero.2 hp) hq
    rw [hid]
    have hpi := pi_pos
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h
      nlinarith
    · intro h
      exact absurd h hp

end NewEigenvalues
