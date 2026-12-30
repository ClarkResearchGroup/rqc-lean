import Mathlib.Analysis.Real.Pi.Bounds
import RqcLean.Haar.NegativeMoment

/-!
# Negative moments of trigonometric polynomials over a small random angle

* **`lintegral_negPow_angle_le`**: let `f(φ) = α + re (ζ e^(iφ))` and `0 < θ ≤ 1`. The mean of `|f(φ)|^(-1/4)` over a
  uniform angle `φ ∈ [0, θ]` is at most `30 θ^(-1/2) |f(ψ)|^(-1/4)`, for every angle `ψ`.
* **`lintegral_negPow_sum_angle_le`**: the same bound for `(∑ a, f_a(φ)²)^(-1/8)`.

**Proof idea.** There are `c₁, c₂` with `|f(φ)| ≥ |sin((φ + c₁)/2) sin((φ + c₂)/2)| |f(ψ)|` for all `φ` and `ψ`. The two
sines are at least a constant times the distance to the nearest zero, and `|φ - φ₀|^(-1/2)` has mean of order
`θ^(-1/2)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Rqc

/-- `x ↦ x ^ (-t)` is decreasing. -/
theorem negPow_anti {t x y : ℝ} (ht : 0 ≤ t) (h : x ≤ y) : negPow t y ≤ negPow t x := by
  unfold negPow
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) ht

/-! ### Real inequalities -/

/-- `|sin x| ≥ |x| / 4` for `|x| ≤ 2` -/
theorem sq_div_four_le_sin_sq {x : ℝ} (hx : |x| ≤ 2) : (x / 4) ^ 2 ≤ Real.sin x ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → y / 4 ≤ Real.sin y := fun y h0 h2 => by
    have hpi := Real.pi_le_four
    have hpi0 := Real.pi_pos
    have hpi3 := Real.pi_gt_three
    have h3 : 2 / Real.pi * (y / 2) ≤ Real.sin (y / 2) :=
      Real.mul_le_sin (by linarith only [h0]) (by linarith only [h2, hpi3])
    have h4 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hpi0]
      linarith only [hpi]
    have h5 : y / 4 ≤ Real.sin (y / 2) := by
      have h6 := mul_le_mul_of_nonneg_right h4 (by linarith only [h0] : 0 ≤ y / 2)
      linarith only [h3, h6]
    have h7 : (1 : ℝ) / 2 ≤ Real.cos (y / 2) := by
      have h8 := Real.one_sub_sq_div_two_le_cos (x := y / 2)
      have h9 : (y / 2) ^ 2 ≤ 1 := by nlinarith only [h0, h2]
      linarith only [h8, h9]
    have h10 : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
      rw [← Real.sin_two_mul]
      congr 1
      ring
    rw [h10]
    nlinarith only [mul_le_mul h5 h7 (by norm_num) ((by linarith only [h0] : 0 ≤ y / 4).trans h5)]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact pow_le_pow_left₀ (by linarith only [h]) (key x h hx) 2
  · rw [abs_of_nonpos h] at hx
    have h1 := pow_le_pow_left₀ (by linarith only [h] : 0 ≤ -x / 4) (key (-x) (by linarith only [h]) hx) 2
    rw [Real.sin_neg, neg_sq] at h1
    refine le_trans (le_of_eq ?_) h1
    ring

/-- `f(φ) = α + R cos(φ + β)` is at least a product of two sines times any other value of `f`. -/
theorem exists_sin_mul_sin_le (α β : ℝ) {R : ℝ} (hR : 0 ≤ R) : ∃ c₁ c₂ : ℝ, ∀ φ ψ : ℝ,
    Real.sin ((φ + c₁) / 2) ^ 2 * Real.sin ((φ + c₂) / 2) ^ 2 * (α + R * Real.cos (ψ + β)) ^ 2 ≤
      (α + R * Real.cos (φ + β)) ^ 2 := by
  have hbound : ∀ ψ : ℝ, (α + R * Real.cos (ψ + β)) ^ 2 ≤ (|α| + R) ^ 2 := fun ψ => by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) 2
    rw [abs_mul, abs_of_nonneg hR]
    exact mul_le_of_le_one_right hR (Real.abs_cos_le_one _)
  -- the case in which `f` has no zero
  have hout : ∀ (c : ℝ) (s : ℝ → ℝ), (∀ φ, Real.sin ((φ + c) / 2) ^ 2 = s φ) →
      (∀ φ, |α| - R + 2 * R * s φ ≤ |α + R * Real.cos (φ + β)|) → R ≤ |α| → ∀ φ ψ : ℝ,
      Real.sin ((φ + c) / 2) ^ 2 * Real.sin ((φ + c) / 2) ^ 2 * (α + R * Real.cos (ψ + β)) ^ 2 ≤
        (α + R * Real.cos (φ + β)) ^ 2 := by
    intro c s hs hf hα φ ψ
    have h0 : 0 ≤ s φ := by
      rw [← hs]
      exact sq_nonneg _
    have h1 : s φ ≤ 1 := by
      rw [← hs]
      exact Real.sin_sq_le_one _
    have h2 : s φ * (|α| + R) ≤ |α + R * Real.cos (φ + β)| := by
      refine le_trans ?_ (hf φ)
      nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hα)]
    rw [hs]
    calc s φ * s φ * (α + R * Real.cos (ψ + β)) ^ 2 ≤ s φ * s φ * (|α| + R) ^ 2 :=
          mul_le_mul_of_nonneg_left (hbound ψ) (mul_nonneg h0 h0)
      _ = (s φ * (|α| + R)) ^ 2 := by ring
      _ ≤ |α + R * Real.cos (φ + β)| ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg h0 (add_nonneg (abs_nonneg _) hR)) h2 2
      _ = _ := sq_abs _
  have hcos : ∀ x : ℝ, Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := fun x => by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  rcases le_total |α| R with h | h
  · rcases hR.eq_or_lt with h0 | h0
    · -- `f = 0`
      have hα : α = 0 := by
        rw [← h0] at h
        exact abs_nonpos_iff.1 h
      refine ⟨0, 0, fun φ ψ => ?_⟩
      rw [← h0, hα]
      simp
    · -- `f(φ) = R (cos(φ + β) - cos γ)`
      obtain ⟨hα1, hα2⟩ := abs_le.1 h
      have hγ : Real.cos (Real.arccos (-α / R)) = -α / R := by
        refine Real.cos_arccos ?_ ?_
        · rw [le_div_iff₀ h0]
          linarith only [hα2]
        · rw [div_le_iff₀ h0]
          linarith only [hα1]
      refine ⟨β + Real.arccos (-α / R), β - Real.arccos (-α / R), fun φ ψ => ?_⟩
      have h1 := Real.cos_sub_cos (φ + β) (Real.arccos (-α / R))
      rw [hγ] at h1
      set s₁ := Real.sin ((φ + (β + Real.arccos (-α / R))) / 2) with hs₁
      set s₂ := Real.sin ((φ + (β - Real.arccos (-α / R))) / 2) with hs₂
      have e1 : (φ + β + Real.arccos (-α / R)) / 2 = (φ + (β + Real.arccos (-α / R))) / 2 := by ring
      have e2 : (φ + β - Real.arccos (-α / R)) / 2 = (φ + (β - Real.arccos (-α / R))) / 2 := by ring
      rw [e1, e2, ← hs₁, ← hs₂] at h1
      have h2 : α + R * Real.cos (φ + β) = R * (-2 * s₁ * s₂) := by
        rw [← h1]
        field_simp
        ring
      have h3 : (|α| + R) ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hR) (by linarith only [h]) 2
      rw [h2]
      calc s₁ ^ 2 * s₂ ^ 2 * (α + R * Real.cos (ψ + β)) ^ 2 ≤ s₁ ^ 2 * s₂ ^ 2 * (2 * R) ^ 2 :=
            mul_le_mul_of_nonneg_left ((hbound ψ).trans h3) (by positivity)
        _ = _ := by ring
  · rcases le_total 0 α with h0 | h0
    · refine ⟨β + Real.pi, β + Real.pi, hout _ (fun φ => Real.cos ((φ + β) / 2) ^ 2) (fun φ => ?_) (fun φ => ?_) h⟩
      · rw [show (φ + (β + Real.pi)) / 2 = (φ + β) / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
      · refine le_trans (le_of_eq ?_) (le_abs_self _)
        rw [abs_of_nonneg h0, hcos (φ + β)]
        ring
    · refine ⟨β, β, hout _ (fun φ => Real.sin ((φ + β) / 2) ^ 2) (fun φ => rfl) (fun φ => ?_) h⟩
      refine le_trans (le_of_eq ?_) (neg_le_abs _)
      rw [abs_of_nonpos h0, hcos (φ + β), Real.sin_sq]
      ring

/-- On an interval of length at most one, `sin((θ s + c)/2)` is at least a multiple of the distance to some point. -/
theorem exists_sq_le_sin_sq {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : ℝ) : ∃ s₀ : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
    (θ / 8) ^ 2 * (s - s₀) ^ 2 ≤ Real.sin ((θ * s + c) / 2) ^ 2 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  set y : ℝ := θ / 2 + c with hy
  set k : ℤ := round (y / (2 * Real.pi)) with hk
  have h1 : |y - k * (2 * Real.pi)| ≤ Real.pi := by
    have h2 := abs_sub_round (y / (2 * Real.pi))
    rw [← hk] at h2
    have h3 : y - k * (2 * Real.pi) = (y / (2 * Real.pi) - k) * (2 * Real.pi) := by
      field_simp
    rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * Real.pi)
    linarith only [h4]
  refine ⟨(k * (2 * Real.pi) - c) / θ, fun s hs => ?_⟩
  set x : ℝ := (θ * s + c - k * (2 * Real.pi)) / 2 with hx
  have hx2 : |x| ≤ 2 := by
    obtain ⟨h5, h6⟩ := abs_le.1 h1
    have h7 : 0 ≤ θ * s := mul_nonneg hθ.le hs.1.le
    have h8 : θ * s ≤ θ := mul_le_of_le_one_right hθ.le hs.2
    rw [abs_le, hx]
    constructor
    · linarith only [h5, h7, hθ1, hpi4, hy]
    · linarith only [h6, h8, hθ1, hpi4, hy]
  have h9 : Real.sin ((θ * s + c) / 2) ^ 2 = Real.sin x ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub, show 2 * ((θ * s + c) / 2) = θ * s + c by ring,
      show 2 * x = θ * s + c - k * (2 * Real.pi) by rw [hx]; ring, Real.cos_sub_int_mul_two_pi]
  rw [h9]
  refine le_trans (le_of_eq ?_) (sq_div_four_le_sin_sq hx2)
  rw [hx]
  field_simp
  ring

/-! ### Integrals -/

/-- The mean of `|s - s₀|^(-1/2)` over `s ∈ (0, 1]` is at most `5`. -/
theorem lintegral_negPow_sub_sq_le (s₀ : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) ((s - s₀) ^ 2) ≤ ENNReal.ofReal 5 := by
  let G : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator fun x => negPow (1 / 4) (x ^ 2)
  have hm : Measurable fun x : ℝ => negPow (1 / 4) (x ^ 2) := (measurable_negPow _).comp (measurable_id.pow_const 2)
  have hG : Measurable G := hm.indicator measurableSet_Ioc
  have hGi : ∫⁻ x, G x = ENNReal.ofReal 2 := by
    change ∫⁻ x, (Ioc (0 : ℝ) 1).indicator (fun x => negPow (1 / 4) (x ^ 2)) x = _
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_congr_fun measurableSet_Ioc (fun y hy => negPow_sq hy.1 _),
      lintegral_ofReal_rpow (by norm_num)]
    norm_num
  have hpt : ∀ x : ℝ, x ≠ 0 → negPow (1 / 4) (x ^ 2) ≤ 1 + (G x + G (-x)) := fun x hx => by
    by_cases h1 : 1 ≤ x ^ 2
    · refine le_trans ?_ le_self_add
      refine (negPow_anti (by norm_num) h1).trans_eq ?_
      simp [negPow]
    · have h2 : |x| ≤ 1 := by
        have h3 := not_le.1 h1
        rw [← sq_abs] at h3
        nlinarith only [h3, abs_nonneg x]
      refine le_trans ?_ le_add_self
      rcases lt_or_gt_of_ne hx with h | h
      · have h4 : -x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith only [h], by rwa [abs_of_neg h] at h2⟩
        refine le_trans (le_of_eq ?_) le_add_self
        change _ = (Ioc (0 : ℝ) 1).indicator (fun x => negPow (1 / 4) (x ^ 2)) (-x)
        rw [indicator_of_mem h4, neg_sq]
      · have h4 : x ∈ Ioc (0 : ℝ) 1 := ⟨h, by rwa [abs_of_pos h] at h2⟩
        refine le_trans (le_of_eq ?_) le_self_add
        change _ = (Ioc (0 : ℝ) 1).indicator (fun x => negPow (1 / 4) (x ^ 2)) x
        rw [indicator_of_mem h4]
  have hG1 : Measurable fun s => G (s - s₀) := hG.comp (measurable_id.sub_const s₀)
  have hG2 : Measurable fun s => G (-(s - s₀)) := hG.comp (measurable_id.sub_const s₀).neg
  have i1 : ∫⁻ s, G (s - s₀) = ENNReal.ofReal 2 := by
    rw [lintegral_sub_right_eq_self G s₀, hGi]
  have i2 : ∫⁻ s, G (-(s - s₀)) = ENNReal.ofReal 2 := by
    rw [lintegral_sub_right_eq_self (fun s => G (-s)) s₀, lintegral_neg_eq_self G, hGi]
  calc ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) ((s - s₀) ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (1 + (G (s - s₀) + G (-(s - s₀)))) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [Measure.ae_ne volume s₀] with s hs
        exact hpt _ (sub_ne_zero.2 hs)
    _ = 1 + ((∫⁻ s in Ioc (0 : ℝ) 1, G (s - s₀)) + ∫⁻ s in Ioc (0 : ℝ) 1, G (-(s - s₀))) := by
        rw [lintegral_add_left measurable_const, lintegral_add_left hG1, setLIntegral_const, Real.volume_Ioc]
        norm_num
    _ ≤ 1 + (ENNReal.ofReal 2 + ENNReal.ofReal 2) :=
        add_le_add le_rfl (add_le_add ((setLIntegral_le_lintegral (Ioc (0 : ℝ) 1) fun s => G (s - s₀)).trans_eq i1)
          ((setLIntegral_le_lintegral (Ioc (0 : ℝ) 1) fun s => G (-(s - s₀))).trans_eq i2))
    _ = ENNReal.ofReal 5 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- The mean of `|sin((θ s + c)/2)|^(-1/2)` over `s ∈ (0, 1]` is at most `15 θ^(-1/2)`. -/
theorem lintegral_negPow_sin_sq_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) (Real.sin ((θ * s + c) / 2) ^ 2) ≤
      ENNReal.ofReal (15 * θ ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨s₀, hs₀⟩ := exists_sq_le_sin_sq hθ hθ1 c
  have hc : negPow (1 / 4) ((θ / 8) ^ 2) ≤ ENNReal.ofReal (3 * θ ^ (-(1 / 2) : ℝ)) := by
    rw [negPow_sq (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((8 : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) ≤ 3 := by
      have h2 : ((8 : ℝ)⁻¹) ^ (-(1 / 2) : ℝ) = √8 := by
        rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv, Real.sqrt_eq_rpow]
      rw [h2, Real.sqrt_le_left (by norm_num)]
      norm_num
    rw [show -(2 * (1 / 4)) = (-(1 / 2) : ℝ) by norm_num, div_eq_mul_inv, Real.mul_rpow hθ.le (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hθ.le _)
  calc ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) (Real.sin ((θ * s + c) / 2) ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) ((θ / 8) ^ 2) * negPow (1 / 4) ((s - s₀) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        rw [← negPow_mul (sq_nonneg _)]
        exact negPow_anti (by norm_num) (hs₀ s hs)
    _ = negPow (1 / 4) ((θ / 8) ^ 2) * ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) ((s - s₀) ^ 2) :=
        lintegral_const_mul _ ((measurable_negPow _).comp ((measurable_id.sub_const s₀).pow_const 2))
    _ ≤ ENNReal.ofReal (3 * θ ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal 5 := by
        gcongr
        exact lintegral_negPow_sub_sq_le s₀
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

theorem negPow_eighth_sq {x : ℝ} : negPow (1 / 8) x ^ 2 = negPow (1 / 4) x := by
  unfold negPow
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **One random angle.** The mean of `|f(φ)|^(-1/4)` over `φ ∈ [0, θ]` is at most `30 θ^(-1/2)` times any value of the
same function, for `f(φ) = α + re (ζ e^(iφ))`. -/
theorem lintegral_negPow_angle_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (α : ℝ) (ζ : ℂ) (ψ : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 8) ((α + (ζ * Complex.exp ((θ * s : ℝ) * Complex.I)).re) ^ 2) ≤
      ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) *
        negPow (1 / 8) ((α + (ζ * Complex.exp ((ψ : ℝ) * Complex.I)).re) ^ 2) := by
  have hf : ∀ φ : ℝ, (ζ * Complex.exp ((φ : ℝ) * Complex.I)).re = ‖ζ‖ * Real.cos (φ + ζ.arg) := fun φ => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ]
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, add_comm ζ.arg φ]
  simp only [hf]
  obtain ⟨c₁, c₂, hc⟩ := exists_sin_mul_sin_le α ζ.arg (norm_nonneg ζ)
  set N := negPow (1 / 8) ((α + ‖ζ‖ * Real.cos (ψ + ζ.arg)) ^ 2) with hN
  have hms : ∀ c : ℝ, Measurable fun s : ℝ => negPow (1 / 4) (Real.sin ((θ * s + c) / 2) ^ 2) := fun c =>
    (measurable_negPow _).comp (by fun_prop)
  calc ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 8) ((α + ‖ζ‖ * Real.cos (θ * s + ζ.arg)) ^ 2)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (negPow (1 / 4) (Real.sin ((θ * s + c₁) / 2) ^ 2) +
          negPow (1 / 4) (Real.sin ((θ * s + c₂) / 2) ^ 2)) * N := by
        refine lintegral_mono fun s => ?_
        refine (negPow_anti (by norm_num) (hc (θ * s) ψ)).trans ?_
        rw [negPow_mul (by positivity), negPow_mul (sq_nonneg _)]
        gcongr
        rw [← negPow_eighth_sq, ← negPow_eighth_sq]
        generalize negPow (1 / 8) (Real.sin ((θ * s + c₁) / 2) ^ 2) = a
        generalize negPow (1 / 8) (Real.sin ((θ * s + c₂) / 2) ^ 2) = b
        rcases le_total a b with h | h
        · calc a * b ≤ b * b := by gcongr
            _ = b ^ 2 := (sq b).symm
            _ ≤ _ := le_add_self
        · calc a * b ≤ a * a := by gcongr
            _ = a ^ 2 := (sq a).symm
            _ ≤ _ := le_self_add
    _ = ((∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) (Real.sin ((θ * s + c₁) / 2) ^ 2)) +
          ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 4) (Real.sin ((θ * s + c₂) / 2) ^ 2)) * N := by
        rw [← lintegral_add_left (hms c₁)]
        exact lintegral_mul_const _ ((hms c₁).add (hms c₂))
    _ ≤ (ENNReal.ofReal (15 * θ ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal (15 * θ ^ (-(1 / 2) : ℝ))) * N := by
        gcongr
        · exact lintegral_negPow_sin_sq_le hθ hθ1 c₁
        · exact lintegral_negPow_sin_sq_le hθ hθ1 c₂
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- **One random angle, for a sum of squares.** -/
theorem lintegral_negPow_sum_angle_le {W : Type*} [Fintype W] {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (α : W → ℝ)
    (ζ : W → ℂ) (ψ : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 8) (∑ a, (α a + (ζ a * Complex.exp ((θ * s : ℝ) * Complex.I)).re) ^ 2) ≤
      ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) *
        negPow (1 / 8) (∑ a, (α a + (ζ a * Complex.exp ((ψ : ℝ) * Complex.I)).re) ^ 2) := by
  classical
  let F : ℝ → W → ℝ := fun φ a => (α a + (ζ a * Complex.exp ((φ : ℝ) * Complex.I)).re) ^ 2
  have hF0 : ∀ φ a, 0 ≤ F φ a := fun φ a => sq_nonneg _
  change ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 8) (∑ a, F (θ * s) a) ≤
    ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) * negPow (1 / 8) (∑ a, F ψ a)
  set S := ∑ a, F ψ a with hS
  set C := ENNReal.ofReal (30 * θ ^ (-(1 / 2) : ℝ)) with hC
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rcases (Finset.sum_nonneg fun a _ => hF0 ψ a : 0 ≤ S).eq_or_lt with h0 | h0
  · have h1 : negPow (1 / 8) S = ⊤ := by rw [show S = 0 from h0.symm, negPow_zero (by norm_num)]
    rw [h1, ENNReal.mul_top hC0]
    exact le_top
  -- a convex combination with the weights `F ψ a / S`
  let p : W → ℝ := fun a => F ψ a / S
  have hp0 : ∀ a, 0 ≤ p a := fun a => div_nonneg (hF0 ψ a) h0.le
  have hp1 : ∑ a, p a = 1 := by
    change ∑ a, F ψ a / S = 1
    rw [← Finset.sum_div, ← hS, div_self h0.ne']
  have hle : ∀ φ, ∑ a, p a * (F φ a * (p a)⁻¹) ≤ ∑ a, F φ a := fun φ => by
    refine Finset.sum_le_sum fun a _ => ?_
    rcases eq_or_ne (p a) 0 with h | h
    · rw [h, zero_mul]
      exact hF0 φ a
    · rw [mul_comm, inv_mul_cancel_right₀ h]
  have hFm : ∀ a, Measurable fun s : ℝ => negPow (1 / 8) (F (θ * s) a) := fun a =>
    (measurable_negPow _).comp (by
      have h1 : Continuous fun s : ℝ => F (θ * s) a := by
        change Continuous fun s : ℝ => (α a + (ζ a * Complex.exp ((θ * s : ℝ) * Complex.I)).re) ^ 2
        fun_prop
      exact h1.measurable)
  have hm : ∀ a, Measurable fun s : ℝ => ENNReal.ofReal (p a) * negPow (1 / 8) (F (θ * s) a * (p a)⁻¹) := fun a => by
    have h1 : (fun s : ℝ => ENNReal.ofReal (p a) * negPow (1 / 8) (F (θ * s) a * (p a)⁻¹)) = fun s =>
        ENNReal.ofReal (p a) * (negPow (1 / 8) (F (θ * s) a) * negPow (1 / 8) (p a)⁻¹) :=
      funext fun s => by rw [negPow_mul (hF0 _ _)]
    rw [h1]
    exact ((hFm a).mul_const _).const_mul _
  calc ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 8) (∑ a, F (θ * s) a)
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ∑ a, ENNReal.ofReal (p a) * negPow (1 / 8) (F (θ * s) a * (p a)⁻¹) :=
        lintegral_mono fun s => (negPow_anti (by norm_num) (hle _)).trans
          (negPow_sum_le hp0 hp1 (fun a => mul_nonneg (hF0 _ a) (inv_nonneg.2 (hp0 a))) (by norm_num))
    _ = ∑ a, ENNReal.ofReal (p a) * ∫⁻ s in Ioc (0 : ℝ) 1, negPow (1 / 8) (F (θ * s) a * (p a)⁻¹) := by
        rw [lintegral_finsetSum _ fun a _ => hm a]
        exact Finset.sum_congr rfl fun a _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ a, ENNReal.ofReal (p a) * (C * negPow (1 / 8) S) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases eq_or_ne (p a) 0 with h | h
        · rw [h, ENNReal.ofReal_zero, zero_mul, zero_mul]
        gcongr
        have h1 : ∀ s : ℝ, negPow (1 / 8) (F (θ * s) a * (p a)⁻¹) =
            negPow (1 / 8) (F (θ * s) a) * negPow (1 / 8) (p a)⁻¹ := fun s => negPow_mul (hF0 _ _) _ _
        have h2 : F ψ a * (p a)⁻¹ = S := by
          have h3 : F ψ a ≠ 0 := fun h3 => h (by change F ψ a / S = 0; rw [h3, zero_div])
          change F ψ a * (F ψ a / S)⁻¹ = S
          field_simp
        simp only [h1]
        rw [lintegral_mul_const _ (hFm a), ← h2, negPow_mul (hF0 _ _), ← mul_assoc]
        gcongr
        exact lintegral_negPow_angle_le hθ hθ1 (α a) (ζ a) ψ
    _ = C * negPow (1 / 8) S := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => hp0 a, hp1, ENNReal.ofReal_one, one_mul]

end Rqc
