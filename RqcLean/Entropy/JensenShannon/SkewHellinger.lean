import RqcLean.Entropy.JensenShannon.Hellinger

/-!
# The Jensen–Shannon divergence of a small step towards another matrix

Let `X, Z` be positive definite, of any traces, `0 ≤ t < 1` and `ω = (1 − t) X + t Z`. This file bounds the
Jensen–Shannon divergence `JS(X, ω)` (`qjs`) by the squared Hellinger distance `h²(X, Z) = re tr (√X − √Z)²`
(`whell 1 X Z`) and the relative entropy with trace correction `D̃(Z‖ω) = D(Z‖ω) − re tr Z + re tr ω` (`drelU`).

## Main results

* `qjs_skew_le_hell_add_drelU`: `JS(X, ω) ≤ t h²(X, Z) + (t/(1 − t))² D̃(Z‖ω)` for `0 ≤ t < 1`;
* `qjs_skew_le_hell_add_four_mul`: `JS(X, ω) ≤ t h²(X, Z) + 4 t² D̃(Z‖ω)` for `0 ≤ t ≤ 1/2`;
* `qjs_skew_le_ten_mul_hell_add`: `JS(X, ω) ≤ 10 t h²(X, Z) + 64 t² D̃(Z‖ω)` for `0 ≤ t ≤ 1/4`;
* `one_add_mul_qjs_skew_le`: the second bound for `t = 1/(1 + R)`, `R ≥ 1`, multiplied by `1 + R`:
  `(1 + R) JS(X, ω) ≤ h²(Z, X) + (4/(1 + R)) D̃(Z‖ω)`.

The bound `qjs_skew_le` of `RqcLean/Entropy/JensenShannon/Skew.lean` has no Hellinger term, but its factor in front of
`D̃(Z‖ω)` is `t/m`, where `2^m t ≤ 1/2`. Here the factor is of order `t²`.

## Proof

Put `P(u) = tr₋((1 − u) X + u ω)` (`pencilNegTrace X ω u`); since `(1 − u) X + u ω = (1 − t u) X + t u Z`, this
vanishes for `0 ≤ t u ≤ 1`. Frenkel's formula writes both entropies as integrals of `P`, with `w = frenkelWeight`:

* `JS(X, ω) = ∫ (w(2u) + w(2(1 − u))) P(u) du` (`qjs_eq_integral_pencil`), where the weight is
  `1/(2 |u| |u − 1| |2u − 1|)` outside `[0, 1]`;
* `((1 − t)/t) D̃(Z‖ω) = ∫ w((1 − t u)/(1 − t)) P(u) du` (`integral_pencil_skew`), and
  `(t/(1 − t))³ w((1 − t u)/(1 − t)) = t/(|1 − t u| (1 − u)²)`.

For `t u > 1` and for `t u ≤ −1` the first weight is at most `t/(|1 − t u| (1 − u)²)`. For `−1 < t u < 0` the bound
`P(u) ≤ −t u (1 − t u) h²(X, Z)` (`pencilNegTrace_skew_le`) shows that the first integrand is at most
`t h²(X, Z)/(1 − u)²`, whose integral over `u < 0` is at most `t h²(X, Z)`.
-/

noncomputable section

namespace Rqc

open Matrix MeasureTheory Set
open scoped ComplexOrder

/-! ## Scalar facts -/

/-- `1/(2ac²) + 1/(2bc²) = 1/(2abc)` for `c = a + b`. -/
theorem inv_add_inv_of_eq_add {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : c = a + b) :
    (2 * a * c ^ 2)⁻¹ + (2 * b * c ^ 2)⁻¹ = (2 * a * b * c)⁻¹ := by
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have h3 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(1 / 2) * b⁻¹ * c⁻¹ ^ 2) * h1 + (-(1 / 2) * a⁻¹ * c⁻¹ ^ 2) * h2 +
    (1 / 2 * a⁻¹ * b⁻¹ * c⁻¹) * h3 - (1 / 2 * a⁻¹ * b⁻¹ * c⁻¹ ^ 2) * h

/-- `w(2u) + w(2(1 − u)) = 1/(2u (u − 1)(2u − 1))` for `u > 1`, `w = frenkelWeight`. -/
theorem frenkelWeight_mid_of_one_lt {u : ℝ} (hu : 1 < u) :
    frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u)) = (2 * u * (u - 1) * (2 * u - 1))⁻¹ := by
  have h := inv_add_inv_of_eq_add (a := u) (b := u - 1) (c := 2 * u - 1)
    (show (0 : ℝ) < u by linarith).ne' (show (0 : ℝ) < u - 1 by linarith).ne'
    (show (0 : ℝ) < 2 * u - 1 by linarith).ne' (by ring)
  unfold frenkelWeight
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * u), abs_of_neg (by linarith : 2 * (1 - u) < 0),
    show -(2 * (1 - u)) * (2 * (1 - u) - 1) ^ 2 = 2 * (u - 1) * (2 * u - 1) ^ 2 by ring]
  exact h

/-- `w(2u) + w(2(1 − u)) = 1/(2(−u)(1 − u)(1 − 2u))` for `u < 0`, `w = frenkelWeight`. -/
theorem frenkelWeight_mid_of_neg {u : ℝ} (hu : u < 0) :
    frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u)) = (2 * (-u) * (1 - u) * (1 - 2 * u))⁻¹ := by
  have h := inv_add_inv_of_eq_add (a := -u) (b := 1 - u) (c := 1 - 2 * u)
    (show (0 : ℝ) < -u by linarith).ne' (show (0 : ℝ) < 1 - u by linarith).ne'
    (show (0 : ℝ) < 1 - 2 * u by linarith).ne' (by ring)
  unfold frenkelWeight
  rw [abs_of_neg (by linarith : 2 * u < 0), abs_of_pos (by linarith : (0 : ℝ) < 2 * (1 - u)),
    show -(2 * u) * (2 * u - 1) ^ 2 = 2 * (-u) * (1 - 2 * u) ^ 2 by ring,
    show 2 * (1 - u) * (2 * (1 - u) - 1) ^ 2 = 2 * (1 - u) * (1 - 2 * u) ^ 2 by ring]
  exact h

theorem cube_mul_inv_scale {d e s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (t / s) ^ 3 * (d / s * (t * e / s) ^ 2)⁻¹ = t * (d * e ^ 2)⁻¹ := by
  obtain ⟨K, hK⟩ : ∃ K, K = t ^ 2 / s ^ 3 := ⟨_, rfl⟩
  have hK0 : K ≠ 0 := by
    rw [hK]
    exact div_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 3 hs)
  have e1 : (t / s) ^ 3 = t * K := by rw [hK]; ring
  have e2 : d / s * (t * e / s) ^ 2 = d * e ^ 2 * K := by rw [hK]; ring
  rw [e1, e2, mul_inv (d * e ^ 2) K]
  calc t * K * ((d * e ^ 2)⁻¹ * K⁻¹) = t * (d * e ^ 2)⁻¹ * (K * K⁻¹) := by ring
    _ = t * (d * e ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hK0, mul_one]

/-- `(t/(1 − t))³ w((1 − t u)/(1 − t)) = t/(|1 − t u| (1 − u)²)`, `w = frenkelWeight`. -/
theorem cube_mul_frenkelWeight_skew {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (u : ℝ) :
    (t / (1 - t)) ^ 3 * frenkelWeight ((1 - t * u) / (1 - t)) = t * (|1 - t * u| * (1 - u) ^ 2)⁻¹ := by
  have hs : 0 < 1 - t := by linarith
  have e : (1 - t * u) / (1 - t) - 1 = t * (1 - u) / (1 - t) := by
    rw [div_sub_one hs.ne', show 1 - t * u - (1 - t) = t * (1 - u) by ring]
  unfold frenkelWeight
  rw [e, abs_div, abs_of_pos hs]
  exact cube_mul_inv_scale hs.ne' h0.ne'

/-- The weight of `JS(X, ω)` is at most `(t/(1 − t))³` times that of `D̃(Z‖ω)` where `t u > 1`. -/
theorem frenkelWeight_mid_le_of_one_lt {t u : ℝ} (h0 : 0 < t) (h1 : t < 1) (hu : 1 < t * u) :
    frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u)) ≤
      (t / (1 - t)) ^ 3 * frenkelWeight ((1 - t * u) / (1 - t)) := by
  have hu1 : 1 < u := by
    by_contra hc
    have hc' : u ≤ 1 := not_lt.1 hc
    have := mul_le_mul_of_nonneg_left hc' h0.le
    linarith
  have hb : 0 < u - 1 := by linarith
  have hp : 0 < t * u - 1 := by linarith
  have hd : 0 < -(1 - t * u) := by linarith
  have hp1 : 0 < 2 * u * (u - 1) * (2 * u - 1) :=
    mul_pos (mul_pos (by linarith) hb) (by linarith)
  have hp2 : 0 < -(1 - t * u) * (1 - u) ^ 2 :=
    mul_pos hd (by rw [show (1 - u) ^ 2 = (u - 1) ^ 2 by ring]; exact pow_pos hb 2)
  rw [frenkelWeight_mid_of_one_lt hu1, cube_mul_frenkelWeight_skew h0 h1, abs_of_neg (by linarith : 1 - t * u < 0),
    ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hp1 hp2]
  have e : t * (2 * u * (u - 1) * (2 * u - 1)) - 1 * (-(1 - t * u) * (1 - u) ^ 2) =
      3 * ((t * u - 1) * (u - 1) ^ 2) + 2 * ((t * u - 1) * (u - 1)) + 4 * (u - 1) ^ 2 + 2 * (u - 1) := by ring
  have i1 := mul_pos hp (pow_pos hb 2)
  have i2 := mul_pos hp hb
  have i3 := pow_pos hb 2
  linarith

/-- The weight of `JS(X, ω)` is at most `(t/(1 − t))³` times that of `D̃(Z‖ω)` where `t u ≤ −1`. -/
theorem frenkelWeight_mid_le_of_le_neg_one {t u : ℝ} (h0 : 0 < t) (h1 : t < 1) (hu0 : u < 0) (hu : t * u ≤ -1) :
    frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u)) ≤
      (t / (1 - t)) ^ 3 * frenkelWeight ((1 - t * u) / (1 - t)) := by
  have ha : 0 < -u := by linarith
  have hr : 0 ≤ -(t * u) - 1 := by linarith
  have hd : 0 < 1 - t * u := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hp1 : 0 < 2 * (-u) * (1 - u) * (1 - 2 * u) :=
    mul_pos (mul_pos (by linarith) h1u) (by linarith)
  have hp2 : 0 < (1 - t * u) * (1 - u) ^ 2 := mul_pos hd (pow_pos h1u 2)
  rw [frenkelWeight_mid_of_neg hu0, cube_mul_frenkelWeight_skew h0 h1, abs_of_pos hd,
    ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hp1 hp2]
  have e : t * (2 * (-u) * (1 - u) * (1 - 2 * u)) - 1 * ((1 - t * u) * (1 - u) ^ 2) =
      (-(t * u) - 1) + 4 * ((-(t * u) - 1) * (-u)) + 3 * ((-(t * u) - 1) * (-u) ^ 2) + 2 * (-u) +
        2 * (-u) ^ 2 := by ring
  have i1 := mul_nonneg hr ha.le
  have i2 := mul_nonneg hr (pow_pos ha 2).le
  have i3 := pow_pos ha 2
  linarith

/-- For `−1 < t u < 0` the weight of `JS(X, ω)` times `−t u (1 − t u)` is at most `t/(1 − u)²`. -/
theorem frenkelWeight_mid_mul_le {t u : ℝ} (hu0 : u < 0) (hu : -1 < t * u) (htu : t * u < 0) :
    (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * (-(t * u) * (1 - t * u)) ≤ t * ((1 - u) ^ 2)⁻¹ := by
  have ha : 0 < -u := by linarith
  have hy : 0 < -(t * u) := by linarith
  have hz : 0 < 1 + t * u := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hp1 : 0 < 2 * (-u) * (1 - u) * (1 - 2 * u) :=
    mul_pos (mul_pos (by linarith) h1u) (by linarith)
  have hp2 : 0 < (1 - u) ^ 2 := pow_pos h1u 2
  rw [frenkelWeight_mid_of_neg hu0, inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ hp1 hp2]
  have e : t * (2 * (-u) * (1 - u) * (1 - 2 * u)) - -(t * u) * (1 - t * u) * (1 - u) ^ 2 =
      2 * (-(t * u) * ((1 - u) * -u)) + -(t * u) * (1 + t * u) * (1 - u) ^ 2 := by ring
  have i1 := mul_pos hy (mul_pos h1u ha)
  have i2 := mul_pos (mul_pos hy hz) hp2
  linarith

/-- `∫_{−L}^0 K/(1 − u)² du ≤ K`. -/
theorem integral_indicator_inv_sq_le {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) :
    Integrable (indicator (Ioc (-L) 0) (fun u : ℝ => K * ((1 - u) ^ 2)⁻¹)) ∧
      ∫ u, indicator (Ioc (-L) 0) (fun u : ℝ => K * ((1 - u) ^ 2)⁻¹) u ≤ K := by
  have hle : -L ≤ 0 := by linarith
  have hne : ∀ u ∈ Icc (-L) 0, (1 : ℝ) - u ≠ 0 := fun u hu =>
    (show (0 : ℝ) < 1 - u by linarith [hu.2]).ne'
  have hcont : ContinuousOn (fun u : ℝ => K * ((1 - u) ^ 2)⁻¹) (Icc (-L) 0) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun u hu => pow_ne_zero 2 (hne u hu))
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).2
    ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self), ?_⟩
  have hderiv : ∀ u ∈ uIcc (-L) 0,
      HasDerivAt (fun u : ℝ => K * (1 - u)⁻¹) (K * ((1 - u) ^ 2)⁻¹) u := by
    intro u hu
    rw [uIcc_of_le hle] at hu
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := (hasDerivAt_id' u).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ => (1 - u)⁻¹) (-(-1) / (1 - u) ^ 2) u := h1.inv (hne u hu)
    exact (h2.const_mul K).congr_deriv (by rw [neg_neg, one_div])
  have hint : IntervalIntegrable (fun u : ℝ => K * ((1 - u) ^ 2)⁻¹) volume (-L) 0 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hle])
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h3 : 0 ≤ K * (1 - -L)⁻¹ := mul_nonneg hK (inv_nonneg.2 (by linarith))
  have h4 : K * (1 - (0 : ℝ))⁻¹ = K := by rw [sub_zero, inv_one, mul_one]
  change K * (1 - (0 : ℝ))⁻¹ - K * (1 - -L)⁻¹ ≤ K
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## The pencil of `X` and `ω = (1 − t) X + t Z` -/

omit [DecidableEq ι] in
/-- `tr₋((1 − u) X + u ω) = 0` for `0 ≤ t u ≤ 1`. -/
theorem pencilNegTrace_skew_eq_zero {X Z : Mat} (hX : X.PosSemidef) (hZ : Z.PosSemidef) {t u : ℝ}
    (h0 : 0 ≤ t * u) (h1 : t * u ≤ 1) : pencilNegTrace X ((1 - t) • X + t • Z) u = 0 := by
  have e : (1 - u) • X + u • ((1 - t) • X + t • Z) = (1 - t * u) • X + (t * u) • Z := by module
  unfold pencilNegTrace
  rw [e]
  exact negTrace_of_posSemidef ((hX.smul (by linarith)).add (hZ.smul h0))

/-- `tr₋((1 − u) X + u ω) ≤ −t u (1 − t u) · re tr (√X − √Z)²` for `t u ≤ 0`. -/
theorem pencilNegTrace_skew_le {X Z : Mat} (hX : X.PosSemidef) (hZ : Z.PosSemidef) {t u : ℝ} (h : t * u ≤ 0) :
    pencilNegTrace X ((1 - t) • X + t • Z) u ≤ -(t * u) * (1 - t * u) * whell 1 X Z := by
  have h1 := negTrace_pencil_le_whell hZ hX (s := 1 - t * u) (by linarith)
  have e : (1 - (1 - t * u)) • Z + (1 - t * u) • X = (1 - u) • X + u • ((1 - t) • X + t • Z) := by module
  have e' : pencilNegTrace Z X (1 - t * u) = pencilNegTrace X ((1 - t) • X + t • Z) u := by
    unfold pencilNegTrace
    rw [e]
  rw [e', StrongKDesign.whell_swap 1 Z X] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- `JS(X, Y) = ∫ (w(2u) + w(2(1 − u))) tr₋((1 − u) X + u Y) du`, `w = frenkelWeight`. -/
theorem qjs_eq_integral_pencil {X Y : Mat} (hX : X.PosDef) (hY : Y.PosDef) :
    Integrable (fun u : ℝ => (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * pencilNegTrace X Y u) ∧
      qjs X Y = ∫ u, (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * pencilNegTrace X Y u := by
  obtain ⟨hF1, hI1⟩ := integral_pencil_left_mid hX hY
  obtain ⟨hF2, hI2⟩ := integral_pencil_right_mid hX hY
  have hq := drelU_add_drelU_mid X Y
  have e : (fun u : ℝ => (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * pencilNegTrace X Y u) =
      fun u : ℝ => frenkelWeight (2 * u) * pencilNegTrace X Y u +
        frenkelWeight (2 * (1 - u)) * pencilNegTrace X Y u := by
    funext u
    exact add_mul _ _ _
  rw [e]
  refine ⟨hF1.add hF2, ?_⟩
  rw [integral_add hF1 hF2, hI1, hI2]
  linarith

/-- `∫ w((1 − t u)/(1 − t)) tr₋((1 − u) X + u ω) du = ((1 − t)/t) D̃(Z‖ω)` for `ω = (1 − t) X + t Z`, `0 < t < 1`,
`w = frenkelWeight`. -/
theorem integral_pencil_skew {X Z : Mat} (hX : X.PosDef) (hZ : Z.PosDef) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Integrable (fun u : ℝ => frenkelWeight ((1 - t * u) / (1 - t)) * pencilNegTrace X ((1 - t) • X + t • Z) u) ∧
      ∫ u, frenkelWeight ((1 - t * u) / (1 - t)) * pencilNegTrace X ((1 - t) • X + t • Z) u =
        (1 - t) / t * drelU Z ((1 - t) • X + t • Z) := by
  have hs : 0 < 1 - t := by linarith
  have hc : 0 < t / (1 - t) := div_pos h0 hs
  have hW : ((1 - t) • X + t • Z).PosDef := posDef_convex_comb hX hZ hs.le h0.le (by ring)
  obtain ⟨hint, hD⟩ := drelU_eq_integral_pencil hZ hW
  have hv : ∀ u : ℝ, 1 / (1 - t) - t / (1 - t) * u = (1 - t * u) / (1 - t) := fun u => by ring
  have hgen : ∀ u v : ℝ, v * (1 - t) = 1 - t * u →
      (1 - v) • Z + v • ((1 - t) • X + t • Z) = (1 - u) • X + u • ((1 - t) • X + t • Z) := by
    intro u v h
    have e1 : (1 - v) • Z + v • ((1 - t) • X + t • Z) = (v * (1 - t)) • X + (1 - v * (1 - t)) • Z := by module
    rw [e1, h]
    module
  have hpt : ∀ u : ℝ, pencilNegTrace Z ((1 - t) • X + t • Z) ((1 - t * u) / (1 - t)) =
      pencilNegTrace X ((1 - t) • X + t • Z) u := by
    intro u
    unfold pencilNegTrace
    rw [hgen u ((1 - t * u) / (1 - t)) (div_mul_cancel₀ _ hs.ne')]
  have h2 := Measure.integral_comp_mul_left (fun x => frenkelWeight (1 / (1 - t) - x) *
    pencilNegTrace Z ((1 - t) • X + t • Z) (1 / (1 - t) - x)) (t / (1 - t))
  have h3 : ∫ x, frenkelWeight (1 / (1 - t) - x) * pencilNegTrace Z ((1 - t) • X + t • Z) (1 / (1 - t) - x) =
      ∫ v, frenkelWeight v * pencilNegTrace Z ((1 - t) • X + t • Z) v :=
    integral_sub_left_eq_self
      (fun v => frenkelWeight v * pencilNegTrace Z ((1 - t) • X + t • Z) v) volume (1 / (1 - t))
  have h4 := (hint.comp_sub_left (1 / (1 - t))).comp_mul_left' hc.ne'
  simp only [hv, hpt] at h2 h4
  refine ⟨h4, ?_⟩
  rw [h2, h3, ← hD, smul_eq_mul, abs_of_pos (inv_pos.2 hc), inv_div]

theorem cube_mul_mul_of_mul_eq_one {c r : ℝ} (h : c * r = 1) (D : ℝ) : c ^ 3 * (r * D) = c ^ 2 * D := by
  linear_combination c ^ 2 * D * h

/-! ## The pointwise comparison -/

/-- **Pointwise comparison of the integrands** of `JS(X, ω)` and of `t h²(X, Z) + (t/(1 − t))² D̃(Z‖ω)`. -/
theorem frenkel_skew_pointwise_le {X Z : Mat} (hX : X.PosDef) (hZ : Z.PosDef) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (u : ℝ) :
    (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * pencilNegTrace X ((1 - t) • X + t • Z) u ≤
      indicator (Ioc (-(1 / t)) 0) (fun u : ℝ => t * whell 1 X Z * ((1 - u) ^ 2)⁻¹) u +
        (t / (1 - t)) ^ 3 *
          (frenkelWeight ((1 - t * u) / (1 - t)) * pencilNegTrace X ((1 - t) • X + t • Z) u) := by
  have hn : 0 ≤ pencilNegTrace X ((1 - t) • X + t • Z) u := negTrace_nonneg _
  have hH : 0 ≤ whell 1 X Z := whell_nonneg PosSemidef.one X Z
  have hind : 0 ≤ indicator (Ioc (-(1 / t)) 0) (fun u : ℝ => t * whell 1 X Z * ((1 - u) ^ 2)⁻¹) u :=
    indicator_nonneg (fun x _ => mul_nonneg (mul_nonneg h0.le hH) (inv_nonneg.2 (sq_nonneg _))) u
  have hs : 0 < 1 - t := by linarith
  have hc : 0 ≤ (t / (1 - t)) ^ 3 := pow_nonneg (div_pos h0 hs).le 3
  -- the two outer regions, where the weights are compared
  have outer : frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u)) ≤
      (t / (1 - t)) ^ 3 * frenkelWeight ((1 - t * u) / (1 - t)) →
      (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * pencilNegTrace X ((1 - t) • X + t • Z) u ≤
        indicator (Ioc (-(1 / t)) 0) (fun u : ℝ => t * whell 1 X Z * ((1 - u) ^ 2)⁻¹) u +
          (t / (1 - t)) ^ 3 *
            (frenkelWeight ((1 - t * u) / (1 - t)) * pencilNegTrace X ((1 - t) • X + t • Z) u) := by
    intro hL
    have h2 := mul_le_mul_of_nonneg_right hL hn
    rw [mul_assoc ((t / (1 - t)) ^ 3)] at h2
    exact h2.trans (le_add_of_nonneg_left hind)
  rcases lt_or_ge 1 (t * u) with hu | hu
  · exact outer (frenkelWeight_mid_le_of_one_lt h0 h1 hu)
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [pencilNegTrace_skew_eq_zero hX.posSemidef hZ.posSemidef (mul_nonneg h0.le hu0) hu]
    simp only [mul_zero, add_zero]
    exact hind
  rcases le_or_gt (t * u) (-1) with hu1 | hu1
  · exact outer (frenkelWeight_mid_le_of_le_neg_one h0 h1 hu0 hu1)
  · have htu : t * u < 0 := mul_neg_of_pos_of_neg h0 hu0
    have hmem : u ∈ Ioc (-(1 / t)) 0 := by
      refine ⟨?_, hu0.le⟩
      rw [← neg_div, div_lt_iff₀ h0, mul_comm u t]
      exact hu1
    rw [indicator_of_mem hmem]
    have hw : 0 ≤ frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u)) :=
      add_nonneg (frenkelWeight_nonneg _) (frenkelWeight_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left
      (pencilNegTrace_skew_le hX.posSemidef hZ.posSemidef (t := t) (u := u) htu.le) hw
    have h3 := mul_le_mul_of_nonneg_right (frenkelWeight_mid_mul_le hu0 hu1 htu) hH
    have h4 : 0 ≤ (t / (1 - t)) ^ 3 *
        (frenkelWeight ((1 - t * u) / (1 - t)) * pencilNegTrace X ((1 - t) • X + t • Z) u) :=
      mul_nonneg hc (mul_nonneg (frenkelWeight_nonneg _) hn)
    calc (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * pencilNegTrace X ((1 - t) • X + t • Z) u
        ≤ (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) *
            (-(t * u) * (1 - t * u) * whell 1 X Z) := h2
      _ = (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) * (-(t * u) * (1 - t * u)) *
            whell 1 X Z := (mul_assoc _ _ _).symm
      _ ≤ t * ((1 - u) ^ 2)⁻¹ * whell 1 X Z := h3
      _ = t * whell 1 X Z * ((1 - u) ^ 2)⁻¹ := mul_right_comm _ _ _
      _ ≤ _ := le_add_of_nonneg_right h4

/-! ## Main results -/

/-- **The Jensen–Shannon divergence of a small step.** For positive definite `X, Z` of any traces, `0 ≤ t < 1` and
`ω = (1 − t) X + t Z`: `JS(X, ω) ≤ t · re tr (√X − √Z)² + (t/(1 − t))² · D̃(Z‖ω)`. -/
theorem qjs_skew_le_hell_add_drelU {X Z : Mat} (hX : X.PosDef) (hZ : Z.PosDef) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) :
    qjs X ((1 - t) • X + t • Z) ≤
      t * whell 1 X Z + (t / (1 - t)) ^ 2 * drelU Z ((1 - t) • X + t • Z) := by
  rcases h0.eq_or_lt with h | h0
  · subst h
    have e : (1 - (0 : ℝ)) • X + (0 : ℝ) • Z = X := by rw [sub_zero, one_smul, zero_smul, add_zero]
    rw [e, qjs_self_eq_zero]
    simp
  have hs : 0 < 1 - t := by linarith
  have hH : 0 ≤ whell 1 X Z := whell_nonneg PosSemidef.one X Z
  have hW : ((1 - t) • X + t • Z).PosDef := posDef_convex_comb hX hZ hs.le h0.le (by ring)
  obtain ⟨hF, hq⟩ := qjs_eq_integral_pencil hX hW
  obtain ⟨hG, hD⟩ := integral_pencil_skew hX hZ h0 h1
  obtain ⟨hI, hIle⟩ := integral_indicator_inv_sq_le (L := 1 / t) (K := t * whell 1 X Z)
    (one_div_pos.2 h0).le (mul_nonneg h0.le hH)
  have hG' := hG.const_mul ((t / (1 - t)) ^ 3)
  have hmono : ∫ u, (frenkelWeight (2 * u) + frenkelWeight (2 * (1 - u))) *
      pencilNegTrace X ((1 - t) • X + t • Z) u ≤
      ∫ u, (indicator (Ioc (-(1 / t)) 0) (fun u : ℝ => t * whell 1 X Z * ((1 - u) ^ 2)⁻¹) u +
        (t / (1 - t)) ^ 3 *
          (frenkelWeight ((1 - t * u) / (1 - t)) * pencilNegTrace X ((1 - t) • X + t • Z) u)) :=
    integral_mono hF (hI.add hG') (frenkel_skew_pointwise_le hX hZ h0 h1)
  rw [integral_add hI hG', integral_const_mul, hD, ← hq] at hmono
  have hr : t / (1 - t) * ((1 - t) / t) = 1 := by
    rw [div_mul_div_comm, mul_comm (1 - t) t, div_self (mul_pos h0 hs).ne']
  have e : (t / (1 - t)) ^ 3 * ((1 - t) / t * drelU Z ((1 - t) • X + t • Z)) =
      (t / (1 - t)) ^ 2 * drelU Z ((1 - t) • X + t • Z) := cube_mul_mul_of_mul_eq_one hr _
  rw [e] at hmono
  linarith

/-- For `0 ≤ t ≤ 1/2` and `ω = (1 − t) X + t Z`: `JS(X, ω) ≤ t · re tr (√X − √Z)² + 4 t² · D̃(Z‖ω)`. -/
theorem qjs_skew_le_hell_add_four_mul {X Z : Mat} (hX : X.PosDef) (hZ : Z.PosDef) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2) :
    qjs X ((1 - t) • X + t • Z) ≤ t * whell 1 X Z + 4 * t ^ 2 * drelU Z ((1 - t) • X + t • Z) := by
  have hs : 0 < 1 - t := by linarith
  have hD : 0 ≤ drelU Z ((1 - t) • X + t • Z) :=
    drelU_nonneg hZ (posDef_convex_comb hX hZ hs.le h0 (by ring))
  have hy : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  have hy2 : (t / (1 - t)) ^ 2 ≤ 4 * t ^ 2 := by
    calc (t / (1 - t)) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (div_nonneg h0 hs.le) hy 2
      _ = 4 * t ^ 2 := by ring
  exact (qjs_skew_le_hell_add_drelU hX hZ h0 (by linarith)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy2 hD))

/-- For `0 ≤ t ≤ 1/4` and `ω = (1 − t) X + t Z`: `JS(X, ω) ≤ 10 t · re tr (√X − √Z)² + 64 t² · D̃(Z‖ω)`, a weaker
form of `qjs_skew_le_hell_add_four_mul`. -/
theorem qjs_skew_le_ten_mul_hell_add {X Z : Mat} (hX : X.PosDef) (hZ : Z.PosDef) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 4) :
    qjs X ((1 - t) • X + t • Z) ≤ 10 * t * whell 1 X Z + 64 * t ^ 2 * drelU Z ((1 - t) • X + t • Z) := by
  have hD : 0 ≤ drelU Z ((1 - t) • X + t • Z) :=
    drelU_nonneg hZ (posDef_convex_comb hX hZ (by linarith) h0 (by ring))
  have hH : 0 ≤ whell 1 X Z := whell_nonneg PosSemidef.one X Z
  exact (qjs_skew_le_hell_add_four_mul hX hZ h0 (by linarith)).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hH)
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t]) hD))

theorem mul_inv_scale_add {a : ℝ} (ha : a ≠ 0) (H D : ℝ) :
    a * (1 / a * H + 4 * (1 / a) ^ 2 * D) = H + 4 / a * D := by
  have h : a * (1 / a) = 1 := mul_one_div_cancel ha
  linear_combination (H + 4 * (1 / a) * D) * h

/-- The bound for the weight `t = 1/(1 + R)`, `R ≥ 1`, multiplied by `1 + R`: with
`ω = (1 − 1/(1 + R)) X + (1/(1 + R)) Z`, `(1 + R) JS(X, ω) ≤ re tr (√Z − √X)² + (4/(1 + R)) D̃(Z‖ω)`. -/
theorem one_add_mul_qjs_skew_le {X Z : Mat} (hX : X.PosDef) (hZ : Z.PosDef) {R : ℝ} (hR : 1 ≤ R) :
    (1 + R) * qjs X ((1 - 1 / (1 + R)) • X + (1 / (1 + R)) • Z) ≤
      whell 1 Z X + 4 / (1 + R) * drelU Z ((1 - 1 / (1 + R)) • X + (1 / (1 + R)) • Z) := by
  have hR1 : 0 < 1 + R := by linarith
  have h := qjs_skew_le_hell_add_four_mul hX hZ (one_div_pos.2 hR1).le
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 1 + R))
  rw [StrongKDesign.whell_swap 1 X Z] at h
  exact (mul_le_mul_of_nonneg_left h hR1.le).trans (le_of_eq (mul_inv_scale_add hR1.ne' _ _))

end Rqc
