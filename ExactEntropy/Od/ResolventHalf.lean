import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import ExactEntropy.Route2.ResolventPath
import ExactEntropy.Route2.KleinM
import ExactEntropy.Spectral.Continuity

/-!
# Lemma R at α = ½: scalar part (od_formal_plan row `ResolventHalf`; od_note Lemma R)

Everything is in the `v²` representation (`s = v²` in the note's `s`-integral), so all integrands
are rational in `v` and have arctan antiderivatives.

* `sqrt_eq_integral : √y = (2/π) ∫₀^∞ y/(y+v²) dv` (`y ≥ 0`), with `integrableOn_I1`;
* `sqrt_sub_sqrt_eq_integral : √y − √x = (2/π) ∫₀^∞ v²((x+v²)⁻¹ − (y+v²)⁻¹) dv`;
* `I2_eq : ∫₀^∞ v²/(λ+v²)² = π/(4√λ)`, `I3_eq : ∫₀^∞ v²/(λ+v²)³ = π/(16 λ √λ)` (+ integrability);
* `whalf a b = 1/(4√a√b(√a+√b))` and `weight_integral :
  (2/π) ∫₀^∞ v² rₐ r_b (rₐ+r_b)/2 dv = whalf a b` (`r = (·+v²)⁻¹`), for all `a, b > 0`, incl. `a = b`;
* matrix: `inv_antitone`, `res_twice`, `trace_Rsub_le` (pathwise), `lemmaR_half_delta` (Δ form),
  `lemmaR_half` (plan form, with `Phalf`, `Ctil`);
* `whalf_pos`, `whalf_comm`, `whalf_self`, `whalf_eq_divdiff` (`= −½ (f'(a)−f'(b))/(a−b)`,
  `f = √·`), `whalf_mul_ge : √(min a b)/8 ≤ whalf a b * (a*b)`.
-/

open MeasureTheory Filter Topology Real Set

noncomputable section

namespace Od

/-! ### arctan building blocks -/

private lemma hasDerivAt_arctan_div {s : ℝ} (hs : 0 < s) (v : ℝ) :
    HasDerivAt (fun v => arctan (v / s)) (s / (s ^ 2 + v ^ 2)) v := by
  have h := ((hasDerivAt_id' v).div_const s).arctan
  have h1 : s ^ 2 + v ^ 2 ≠ 0 := by positivity
  convert h using 1
  field_simp

private lemma tendsto_arctan_div {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v => arctan (v / s)) atTop (𝓝 (π / 2)) :=
  tendsto_nhds_of_tendsto_nhdsWithin (tendsto_arctan_atTop.comp (tendsto_id.atTop_div_const hs))

private lemma tendsto_v_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℝ => v / (c + v ^ 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with v hv
    positivity
  · filter_upwards [eventually_gt_atTop 0] with v hv
    rw [div_le_iff₀ (by positivity)]
    rw [inv_mul_eq_div, le_div_iff₀ hv]
    nlinarith

private lemma tendsto_v_div_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℝ => v / (c + v ^ 2) ^ 2) atTop (𝓝 0) := by
  have h0 : Tendsto (fun v : ℝ => c⁻¹ * (v / (c + v ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_v_div hc).const_mul c⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with v hv
    positivity
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have h1 : 0 < c + v ^ 2 := by positivity
    rw [← div_eq_inv_mul, div_div, sq]
    apply div_le_div_of_nonneg_left hv.le (by positivity)
    nlinarith

/-! ### the three rational integrals, parametrised by `s = √λ > 0` -/

private lemma hasDerivAt_F1 {s : ℝ} (hs : 0 < s) (v : ℝ) :
    HasDerivAt (fun v => s * arctan (v / s)) (s ^ 2 / (s ^ 2 + v ^ 2)) v := by
  convert (hasDerivAt_arctan_div hs v).const_mul s using 1
  ring

private lemma hasDerivAt_v_div (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun v => v / (c + v ^ 2)) ((c - v ^ 2) / (c + v ^ 2) ^ 2) v := by
  have h1 : c + v ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' v).div ((hasDerivAt_pow 2 v).const_add c) h1
  convert h using 1
  norm_num
  ring

private lemma hasDerivAt_v_div_sq (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun v => v / (c + v ^ 2) ^ 2) ((c - 3 * v ^ 2) / (c + v ^ 2) ^ 3) v := by
  have h1 : (c + v ^ 2) ^ 2 ≠ 0 := by positivity
  have h1' : c + v ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id' v).div (((hasDerivAt_pow 2 v).const_add c).pow 2) h1
  convert h using 1
  norm_num
  field_simp
  ring

private lemma hasDerivAt_F2 {s : ℝ} (hs : 0 < s) (v : ℝ) :
    HasDerivAt (fun v => (2 * s)⁻¹ * arctan (v / s) - 1 / 2 * (v / (s ^ 2 + v ^ 2)))
      (v ^ 2 / (s ^ 2 + v ^ 2) ^ 2) v := by
  have hc : 0 < s ^ 2 := by positivity
  have h := ((hasDerivAt_arctan_div hs v).const_mul (2 * s)⁻¹).sub
    ((hasDerivAt_v_div (s ^ 2) v hc).const_mul (1 / 2 : ℝ))
  have h1 : s ^ 2 + v ^ 2 ≠ 0 := by positivity
  convert h using 1
  field_simp; ring

private lemma hasDerivAt_F3 {s : ℝ} (hs : 0 < s) (v : ℝ) :
    HasDerivAt (fun v => (8 * s ^ 3)⁻¹ * arctan (v / s) + (8 * s ^ 2)⁻¹ * (v / (s ^ 2 + v ^ 2))
        - 4⁻¹ * (v / (s ^ 2 + v ^ 2) ^ 2))
      (v ^ 2 / (s ^ 2 + v ^ 2) ^ 3) v := by
  have hc : 0 < s ^ 2 := by positivity
  have h := (((hasDerivAt_arctan_div hs v).const_mul (8 * s ^ 3)⁻¹).add
    ((hasDerivAt_v_div (s ^ 2) v hc).const_mul (8 * s ^ 2)⁻¹)).sub
    ((hasDerivAt_v_div_sq (s ^ 2) v hc).const_mul (4⁻¹ : ℝ))
  have h1 : s ^ 2 + v ^ 2 ≠ 0 := by positivity
  convert h using 1
  field_simp
  ring

private lemma tendsto_F1 {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v => s * arctan (v / s)) atTop (𝓝 (s * (π / 2))) :=
  (tendsto_arctan_div hs).const_mul s

private lemma tendsto_F2 {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v => (2 * s)⁻¹ * arctan (v / s) - 1 / 2 * (v / (s ^ 2 + v ^ 2))) atTop
      (𝓝 ((2 * s)⁻¹ * (π / 2) - 0)) := by
  have h := ((tendsto_arctan_div hs).const_mul (2 * s)⁻¹).sub
    ((tendsto_v_div (by positivity : 0 < s ^ 2)).const_mul (1 / 2 : ℝ))
  rwa [mul_zero] at h

private lemma tendsto_F3 {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v => (8 * s ^ 3)⁻¹ * arctan (v / s) + (8 * s ^ 2)⁻¹ * (v / (s ^ 2 + v ^ 2))
        - 4⁻¹ * (v / (s ^ 2 + v ^ 2) ^ 2)) atTop
      (𝓝 ((8 * s ^ 3)⁻¹ * (π / 2) + (8 * s ^ 2)⁻¹ * 0 - 4⁻¹ * 0)) :=
  (((tendsto_arctan_div hs).const_mul _).add ((tendsto_v_div (by positivity)).const_mul _)).sub
    ((tendsto_v_div_sq (by positivity)).const_mul _)

private lemma I1s {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => s ^ 2 / (s ^ 2 + v ^ 2)) (Ioi 0) ∧
      ∫ v in Ioi (0:ℝ), s ^ 2 / (s ^ 2 + v ^ 2) = s * (π / 2) := by
  have hd : ∀ v ∈ Ici (0:ℝ), HasDerivAt (fun v => s * arctan (v / s))
      (s ^ 2 / (s ^ 2 + v ^ 2)) v := fun v _ => hasDerivAt_F1 hs v
  have hp : ∀ v ∈ Ioi (0:ℝ), 0 ≤ s ^ 2 / (s ^ 2 + v ^ 2) := fun v _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (tendsto_F1 hs), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (tendsto_F1 hs)]
  simp

private lemma I2s {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => v ^ 2 / (s ^ 2 + v ^ 2) ^ 2) (Ioi 0) ∧
      ∫ v in Ioi (0:ℝ), v ^ 2 / (s ^ 2 + v ^ 2) ^ 2 = π / (4 * s) := by
  have hd := fun v (_ : v ∈ Ici (0:ℝ)) => hasDerivAt_F2 hs v
  have hp : ∀ v ∈ Ioi (0:ℝ), 0 ≤ v ^ 2 / (s ^ 2 + v ^ 2) ^ 2 := fun v _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (tendsto_F2 hs), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (tendsto_F2 hs)]
  simp only [zero_div, arctan_zero, mul_zero, sub_zero]
  field_simp
  ring

private lemma I3s {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ => v ^ 2 / (s ^ 2 + v ^ 2) ^ 3) (Ioi 0) ∧
      ∫ v in Ioi (0:ℝ), v ^ 2 / (s ^ 2 + v ^ 2) ^ 3 = π / (16 * s ^ 3) := by
  have hd := fun v (_ : v ∈ Ici (0:ℝ)) => hasDerivAt_F3 hs v
  have hp : ∀ v ∈ Ioi (0:ℝ), 0 ≤ v ^ 2 / (s ^ 2 + v ^ 2) ^ 3 := fun v _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp (tendsto_F3 hs), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (tendsto_F3 hs)]
  simp only [zero_div, arctan_zero, mul_zero, add_zero, sub_zero]
  field_simp
  ring

/-! ### public statements in terms of `λ` -/

private lemma sq_sqrt' {y : ℝ} (hy : 0 ≤ y) : √y ^ 2 = y := Real.sq_sqrt hy

theorem integrableOn_I1 {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun v : ℝ => y / (y + v ^ 2)) (Ioi 0) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · have h := (I1s (Real.sqrt_pos.2 hy)).1
    rwa [sq_sqrt' hy.le] at h

/-- `√y = (2/π) ∫₀^∞ y/(y+v²) dv` for `y ≥ 0`. -/
theorem sqrt_eq_integral {y : ℝ} (hy : 0 ≤ y) :
    √y = (2 / π) * ∫ v in Ioi (0:ℝ), y / (y + v ^ 2) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · have h := (I1s (Real.sqrt_pos.2 hy)).2
    rw [sq_sqrt' hy.le] at h
    rw [h]
    field_simp [Real.pi_pos.ne']

theorem integrableOn_I2 {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun v : ℝ => v ^ 2 / (l + v ^ 2) ^ 2) (Ioi 0) := by
  have h := (I2s (Real.sqrt_pos.2 hl)).1
  rwa [sq_sqrt' hl.le] at h

/-- `∫₀^∞ v²/(λ+v²)² dv = π/(4√λ)`. -/
theorem I2_eq {l : ℝ} (hl : 0 < l) :
    ∫ v in Ioi (0:ℝ), v ^ 2 / (l + v ^ 2) ^ 2 = π / (4 * √l) := by
  have h := (I2s (Real.sqrt_pos.2 hl)).2
  rwa [sq_sqrt' hl.le] at h

theorem integrableOn_I3 {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun v : ℝ => v ^ 2 / (l + v ^ 2) ^ 3) (Ioi 0) := by
  have h := (I3s (Real.sqrt_pos.2 hl)).1
  rwa [sq_sqrt' hl.le] at h

/-- `∫₀^∞ v²/(λ+v²)³ dv = π/(16 λ √λ)`. -/
theorem I3_eq {l : ℝ} (hl : 0 < l) :
    ∫ v in Ioi (0:ℝ), v ^ 2 / (l + v ^ 2) ^ 3 = π / (16 * (l * √l)) := by
  have h := (I3s (Real.sqrt_pos.2 hl)).2
  have e : √l ^ 3 = l * √l := by rw [pow_succ, sq_sqrt' hl.le]
  rwa [sq_sqrt' hl.le, e] at h

/-- The `f' = 1/(2√·)` representation: `(2/π) ∫₀^∞ v²/(λ+v²)² dv = 1/(2√λ)`. -/
theorem deriv_sqrt_eq_integral {l : ℝ} (hl : 0 < l) :
    (2 / π) * ∫ v in Ioi (0:ℝ), v ^ 2 / (l + v ^ 2) ^ 2 = 1 / (2 * √l) := by
  rw [I2_eq hl]
  have := Real.sqrt_pos.2 hl
  field_simp [Real.pi_pos.ne']
  ring

/-- The `v²`-resolvent integrand, integrable for `y ≥ 0` (`O(v⁻²)`). -/
theorem integrableOn_v2_res_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun v : ℝ => v ^ 2 * ((x + v ^ 2)⁻¹ - (y + v ^ 2)⁻¹)) (Ioi 0) := by
  refine ((integrableOn_I1 hy).sub (integrableOn_I1 hx)).congr_fun (fun v hv => ?_) measurableSet_Ioi
  have hv : 0 < v := hv
  have h1 : x + v ^ 2 ≠ 0 := by positivity
  have h2 : y + v ^ 2 ≠ 0 := by positivity
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- `√y − √x = (2/π) ∫₀^∞ v² ((x+v²)⁻¹ − (y+v²)⁻¹) dv` for `x, y ≥ 0`. -/
theorem sqrt_sub_sqrt_eq_integral {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √y - √x = (2 / π) * ∫ v in Ioi (0:ℝ), v ^ 2 * ((x + v ^ 2)⁻¹ - (y + v ^ 2)⁻¹) := by
  rw [sqrt_eq_integral hy, sqrt_eq_integral hx, ← mul_sub,
    ← integral_sub (integrableOn_I1 hy) (integrableOn_I1 hx)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have hv : 0 < v := hv
  have h1 : x + v ^ 2 ≠ 0 := by positivity
  have h2 : y + v ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### the Schur weight -/

/-- The α = ½ weight `κ_{1/2}(a,b) = 1/(4√a√b(√a+√b))`. -/
def whalf (a b : ℝ) : ℝ := 1 / (4 * √a * √b * (√a + √b))

/-- The weight integrand `v² rₐ r_b (rₐ + r_b)/2`, `r_c = (c+v²)⁻¹`. -/
def wint (a b v : ℝ) : ℝ :=
  v ^ 2 * ((a + v ^ 2)⁻¹ * (b + v ^ 2)⁻¹ * (((a + v ^ 2)⁻¹ + (b + v ^ 2)⁻¹) / 2))

theorem wint_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℝ) : 0 ≤ wint a b v := by
  unfold wint; positivity

theorem wint_comm (a b v : ℝ) : wint a b v = wint b a v := by
  unfold wint; ring

private lemma wint_eq_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (v : ℝ) :
    wint a b v = (v ^ 2 / (b + v ^ 2) ^ 2 - v ^ 2 / (a + v ^ 2) ^ 2) / (2 * (a - b)) := by
  have h1 : a + v ^ 2 ≠ 0 := by positivity
  have h2 : b + v ^ 2 ≠ 0 := by positivity
  have h3 : a - b ≠ 0 := sub_ne_zero.2 hab
  unfold wint
  field_simp
  ring

private lemma wint_eq_self {a : ℝ} (ha : 0 < a) (v : ℝ) :
    wint a a v = v ^ 2 / (a + v ^ 2) ^ 3 := by
  have h1 : a + v ^ 2 ≠ 0 := by positivity
  unfold wint
  field_simp
  ring

theorem integrableOn_wint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (wint a b) (Ioi 0) := by
  by_cases hab : a = b
  · subst hab
    exact (integrableOn_I3 ha).congr_fun (fun v _ => (wint_eq_self ha v).symm) measurableSet_Ioi
  · have h : IntegrableOn (fun v : ℝ => (v ^ 2 / (b + v ^ 2) ^ 2 - v ^ 2 / (a + v ^ 2) ^ 2) /
        (2 * (a - b))) (Ioi 0) := ((integrableOn_I2 hb).sub (integrableOn_I2 ha)).div_const _
    exact h.congr_fun (fun v _ => (wint_eq_ne ha hb hab v).symm) measurableSet_Ioi

/-- `(2/π) ∫₀^∞ v² rₐ r_b (rₐ+r_b)/2 dv = 1/(4√a√b(√a+√b))`, for all `a, b > 0` (incl. `a = b`). -/
theorem weight_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (2 / π) * ∫ v in Ioi (0:ℝ), wint a b v = whalf a b := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have hpi := Real.pi_pos.ne'
  unfold whalf
  by_cases hab : a = b
  · subst hab
    rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ => wint_eq_self ha v), I3_eq ha]
    rw [show a * √a = √a ^ 3 by rw [pow_succ, sq_sqrt' ha.le]]
    field_simp
    ring
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ => wint_eq_ne ha hb hab v),
      integral_div, integral_sub (integrableOn_I2 hb) (integrableOn_I2 ha), I2_eq ha, I2_eq hb]
    have ea : a = √a ^ 2 := (sq_sqrt' ha.le).symm
    have eb : b = √b ^ 2 := (sq_sqrt' hb.le).symm
    have hne : √a - √b ≠ 0 := by
      intro h; apply hab; rw [ea, eb, sub_eq_zero.1 h]
    have hab' : a - b = (√a - √b) * (√a + √b) := by rw [ea, eb]; simp; ring
    rw [hab']
    field_simp

theorem whalf_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < whalf a b := by
  have := Real.sqrt_pos.2 ha
  have := Real.sqrt_pos.2 hb
  unfold whalf; positivity

theorem whalf_comm (a b : ℝ) : whalf a b = whalf b a := by
  unfold whalf; ring

theorem whalf_self {a : ℝ} (ha : 0 < a) : whalf a a = 1 / (8 * (a * √a)) := by
  have hs := Real.sqrt_pos.2 ha
  unfold whalf
  rw [show a * √a = √a ^ 3 by rw [pow_succ, sq_sqrt' ha.le]]
  field_simp
  ring

/-- `whalf` is the divided difference `−½ (f'(a) − f'(b))/(a − b)` of `f' = 1/(2√·)`. -/
theorem whalf_eq_divdiff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    whalf a b = -(1 / 2) * ((1 / (2 * √a) - 1 / (2 * √b)) / (a - b)) := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have ea : a = √a ^ 2 := (sq_sqrt' ha.le).symm
  have eb : b = √b ^ 2 := (sq_sqrt' hb.le).symm
  have hne : √a - √b ≠ 0 := by
    intro h; apply hab; rw [ea, eb, sub_eq_zero.1 h]
  have hab' : a - b = (√a - √b) * (√a + √b) := by rw [ea, eb]; simp; ring
  unfold whalf
  rw [hab']
  field_simp
  ring

/-- `whalf a b · ab = √a√b/(4(√a+√b)) ≥ √(min a b)/8`. -/
theorem whalf_mul_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √(min a b) / 8 ≤ whalf a b * (a * b) := by
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have e : whalf a b * (a * b) = √a * √b / (4 * (√a + √b)) := by
    unfold whalf
    rw [← Real.mul_self_sqrt ha.le, ← Real.mul_self_sqrt hb.le,
      Real.sqrt_mul_self hsa.le, Real.sqrt_mul_self hsb.le]
    field_simp
  rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hm : √(min a b) = min √a √b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt h)]
    · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt h)]
  rw [hm]
  rcases le_total √a √b with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith


/-! ### Matrix part: the resolvent step (Lemma R, α = ½) -/

section MatrixPart

open Matrix
open scoped ComplexOrder

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

section
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- Loewner antitonicity of the inverse (copy of the probe's `od_inv_antitone`). -/
theorem inv_antitone {P Q : Mat} (hP : P.PosDef) (hPQ : (Q - P).PosSemidef) :
    (P⁻¹ - Q⁻¹).PosSemidef := by
  rw [← Matrix.le_iff]
  have h : P ≤ Q := Matrix.le_iff.mpr hPQ
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.ringInverse_le_ringInverse h hP.isStrictlyPositive

end

/-- The resolvent identity applied twice: `B⁻¹ = R − R(B−A)R + R(B−A)B⁻¹(B−A)R`, `R = A⁻¹`. -/
theorem res_twice {A B : Mat} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    B⁻¹ = A⁻¹ - A⁻¹ * (B - A) * A⁻¹ + A⁻¹ * (B - A) * B⁻¹ * (B - A) * A⁻¹ := by
  have hAR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hRA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hBS : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hSB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have e1 : B⁻¹ * (B - A) * A⁻¹ = A⁻¹ - B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hSB, Matrix.one_mul, Matrix.mul_assoc B⁻¹ A A⁻¹, hAR,
      Matrix.mul_one]
  have e2 : A⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ B B⁻¹, hBS, Matrix.mul_one, hRA,
      Matrix.one_mul]
  have e3 : A⁻¹ * (B - A) * B⁻¹ * (B - A) * A⁻¹ = A⁻¹ * (B - A) * (B⁻¹ * (B - A) * A⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [e3, e1, Matrix.mul_sub (A⁻¹ * (B - A)), e2]
  abel

/-- Pathwise trace inequality: with `R = (ρ+s)⁻¹`, `R_Y = (Y+s)⁻¹`, `Δ = Y − ρ`,
`re tr R − re tr R_Y ≤ re tr(RΔR) − (1+ε)⁻¹ re tr(RΔRRΔ)`, if `Y ⪯ (1+ε)ρ`. -/
theorem trace_Rsub_le {ρ Y : Mat} (hρ : ρ.PosDef) (hY : Y.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ((1 + ε) • ρ - Y).PosSemidef) {s : ℝ} (hs : 0 < s) :
    ((ρ + s • (1 : Mat))⁻¹).trace.re - ((Y + s • (1 : Mat))⁻¹).trace.re ≤
      ((ρ + s • (1 : Mat))⁻¹ * (Y - ρ) * (ρ + s • (1 : Mat))⁻¹).trace.re
        - (1 + ε)⁻¹ * ((ρ + s • (1 : Mat))⁻¹ * (Y - ρ) * (ρ + s • (1 : Mat))⁻¹ *
            (ρ + s • (1 : Mat))⁻¹ * (Y - ρ)).trace.re := by
  set A := ρ + s • (1 : Mat) with hAdef
  set B := Y + s • (1 : Mat) with hBdef
  set Δ := Y - ρ with hΔdef
  have hApd : A.PosDef := hρ.add_posSemidef (PosDef.one.smul hs).posSemidef
  have hBpd : B.PosDef := PosDef.posSemidef_add hY (PosDef.one.smul hs)
  have hAu : IsUnit A.det := hApd.det_pos.ne'.isUnit
  have hBu : IsUnit B.det := hBpd.det_pos.ne'.isUnit
  have hBA : B - A = Δ := by rw [hAdef, hBdef, hΔdef]; abel
  have hid := res_twice hAu hBu
  rw [hBA] at hid
  set R := A⁻¹ with hRdef
  set S := B⁻¹ with hSdef
  have hRh : R.IsHermitian := hApd.1.inv
  have hΔh : Δ.IsHermitian := hY.1.sub hρ.1
  -- trace decomposition
  have htr : R.trace - S.trace = (R * Δ * R).trace - (R * Δ * S * Δ * R).trace := by
    conv_lhs => rw [hid]
    rw [Matrix.trace_add, Matrix.trace_sub]; ring
  -- `X = ΔRRΔ = (RΔ)ᴴ(RΔ) ⪰ 0`
  set X := Δ * R * R * Δ with hXdef
  have hXpsd : X.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (R * Δ)
    have e : (R * Δ)ᴴ * (R * Δ) = X := by
      rw [Matrix.conjTranspose_mul, hRh.eq, hΔh.eq, hXdef]; simp only [Matrix.mul_assoc]
    rwa [e] at h
  have hc1 : (R * Δ * S * Δ * R).trace = (S * X).trace := by
    have h := Matrix.trace_mul_comm (R * Δ) (S * Δ * R)
    simp only [Matrix.mul_assoc] at h ⊢
    rw [h, hXdef]; simp only [Matrix.mul_assoc]
  have hc2 : (R * Δ * R * R * Δ).trace = (R * X).trace := by
    rw [hXdef]; simp only [Matrix.mul_assoc]
  -- `S − (1+ε)⁻¹ R ⪰ 0`
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  have hQinv : ((1 + ε) • A)⁻¹ = (1 + ε)⁻¹ • R := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hε1.ne', one_smul, hRdef,
      Matrix.nonsing_inv_mul A hAu]
  have hQP : ((1 + ε) • A - B).PosSemidef := by
    have e : (1 + ε) • A - B = ((1 + ε) • ρ - Y) + (ε * s) • (1 : Mat) := by
      rw [hAdef, hBdef]
      ext i j
      by_cases h : i = j <;> simp [h, Complex.real_smul]; ring_nf
    rw [e]
    exact hle.add (PosSemidef.one.smul (mul_nonneg hε hs.le))
  have hSR : (S - (1 + ε)⁻¹ • R).PosSemidef := by
    have h := inv_antitone hBpd hQP
    rwa [hQinv] at h
  have hmain : (1 + ε)⁻¹ * (R * X).trace.re ≤ (S * X).trace.re := by
    have h := Route2.re_trace_mul_nonneg hSR hXpsd
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul] at h
    linarith
  have hre := congrArg Complex.re htr
  simp only [Complex.sub_re] at hre
  rw [hc1] at hre
  rw [hc2]
  linarith

/-! #### eigenbasis bookkeeping -/

private lemma conj_mul {V : Mat} (hV : Vᴴ * V = 1) (X Z : Mat) :
    V * X * Vᴴ * (V * Z * Vᴴ) = V * (X * Z) * Vᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

private lemma trace_conj {V : Mat} (hV : Vᴴ * V = 1) (X : Mat) :
    (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

private lemma re_trace_diag (r : Fin d → ℝ) :
    (diagonal (fun k => (r k : ℂ))).trace.re = ∑ k, r k := by
  simp [Matrix.trace_diagonal, Complex.re_sum]

private lemma re_trace_diag_mid (r : Fin d → ℝ) (D : Mat) :
    (diagonal (fun k => (r k : ℂ)) * D * diagonal (fun k => (r k : ℂ))).trace.re =
      ∑ i, (D i i).re * r i ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma re_trace_diag_quad (r : Fin d → ℝ) {D : Mat} (hD : D.IsHermitian) :
    (diagonal (fun k => (r k : ℂ)) * D * diagonal (fun k => (r k : ℂ)) *
        diagonal (fun k => (r k : ℂ)) * D).trace.re =
      ∑ i, ∑ j, ‖D i j‖ ^ 2 * (r i * r j ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hji : D j i = star (D i j) := (hD.apply j i).symm
  rw [hji]
  have e : (r i : ℂ) * D i j * (r j : ℂ) * (r j : ℂ) * star (D i j) =
      ((r i * r j ^ 2 : ℝ) : ℂ) * (D i j * (starRingEnd ℂ) (D i j)) := by
    simp only [Complex.star_def]; push_cast; ring
  rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- symmetrisation `Σᵢⱼ cᵢⱼ rᵢ rⱼ² = Σᵢⱼ cᵢⱼ rᵢ rⱼ (rᵢ+rⱼ)/2` for symmetric `c`. -/
private lemma sum_symm (c : Fin d → Fin d → ℝ) (hc : ∀ i j, c i j = c j i) (r : Fin d → ℝ) :
    ∑ i, ∑ j, c i j * (r i * r j ^ 2) = ∑ i, ∑ j, c i j * (r i * r j * ((r i + r j) / 2)) := by
  have h : ∑ i, ∑ j, c i j * (r i ^ 2 * r j) = ∑ i, ∑ j, c i j * (r i * r j ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hc j i]; ring
  have h2 : ∑ i, ∑ j, c i j * (r i * r j * ((r i + r j) / 2)) =
      (∑ i, ∑ j, c i j * (r i ^ 2 * r j) + ∑ i, ∑ j, c i j * (r i * r j ^ 2)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, h]; ring

/-- Pathwise inequality in eigen-coordinates, for `v > 0` (`s = v²`). -/
private lemma pathwise {ρ Y : Mat} (hρ : ρ.PosDef) (hY : Y.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ((1 + ε) • ρ - Y).PosSemidef) {v : ℝ} (hv : 0 < v) :
    ∑ k, v ^ 2 * ((hρ.1.eigenvalues k + v ^ 2)⁻¹ - (hY.1.eigenvalues k + v ^ 2)⁻¹) ≤
      ∑ i, (((hρ.1.eigenvectorUnitary : Mat)ᴴ * (Y - ρ) * (hρ.1.eigenvectorUnitary : Mat)) i i).re
          * (v ^ 2 / (hρ.1.eigenvalues i + v ^ 2) ^ 2)
        - (1 + ε)⁻¹ * ∑ i, ∑ j,
          ‖((hρ.1.eigenvectorUnitary : Mat)ᴴ * (Y - ρ) * (hρ.1.eigenvectorUnitary : Mat)) i j‖ ^ 2
            * wint (hρ.1.eigenvalues i) (hρ.1.eigenvalues j) v := by
  set V : Mat := (hρ.1.eigenvectorUnitary : Mat) with hVdef
  set W : Mat := (hY.1.eigenvectorUnitary : Mat) with hWdef
  set l := hρ.1.eigenvalues with hldef
  set m := hY.1.eigenvalues with hmdef
  set Dt := Vᴴ * (Y - ρ) * V with hDtdef
  have hs : 0 < v ^ 2 := by positivity
  have hVV : Vᴴ * V = 1 := Route2.eig_unitary hρ.1
  have hVV' : V * Vᴴ = 1 := Route2.eig_unitary' hρ.1
  have hWW : Wᴴ * W = 1 := Route2.eig_unitary hY.1
  have hl : ∀ k, 0 < l k := hρ.eigenvalues_pos
  have hm : ∀ k, 0 ≤ m k := hY.eigenvalues_nonneg
  set r : Fin d → ℝ := fun k => (l k + v ^ 2)⁻¹ with hrdef
  set Dr : Mat := diagonal (fun k => (r k : ℂ)) with hDrdef
  have hR : (ρ + v ^ 2 • (1 : Mat))⁻¹ = V * Dr * Vᴴ := by
    exact Route2.res_eig hρ.1 (v ^ 2) (fun k => by linarith [hl k])
  have hRY : (Y + v ^ 2 • (1 : Mat))⁻¹ =
      W * diagonal (fun k => (((m k + v ^ 2)⁻¹ : ℝ) : ℂ)) * Wᴴ := by
    exact Route2.res_eig hY.1 (v ^ 2) (fun k => by linarith [hm k])
  have hΔ : Y - ρ = V * Dt * Vᴴ := by
    rw [hDtdef]; simp only [← Matrix.mul_assoc]; rw [hVV', Matrix.one_mul, Matrix.mul_assoc, hVV',
      Matrix.mul_one]
  have hDth : Dt.IsHermitian := by
    rw [hDtdef]; exact isHermitian_conjTranspose_mul_mul V (hY.1.sub hρ.1)
  have key := trace_Rsub_le hρ hY hε hle hs
  rw [hR, hRY, hΔ] at key
  simp only [conj_mul hVV] at key
  rw [trace_conj hVV, trace_conj hWW, trace_conj hVV, trace_conj hVV, re_trace_diag, re_trace_diag,
    re_trace_diag_mid, re_trace_diag_quad r hDth] at key
  have hsym := sum_symm (fun i j => ‖Dt i j‖ ^ 2) (fun i j => by
    show ‖Dt i j‖ ^ 2 = ‖Dt j i‖ ^ 2
    rw [← hDth.apply i j, norm_star]) r
  rw [hsym] at key
  -- multiply by `v²`
  have key2 := mul_le_mul_of_nonneg_left key hs.le
  refine le_of_eq_of_le ?_ (key2.trans_eq ?_)
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  · rw [mul_sub, Finset.mul_sum, mul_left_comm, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hrdef]
      field_simp
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hrdef, wint]
      ring

/-- **Lemma R at α = ½ (Δ form).** For `ρ ≻ 0`, `Y ⪰ 0`, `Y ⪯ (1+ε)ρ`, with `V, λ` the
eigenvectors/values of `ρ` and `Δ̃ = Vᴴ(Y−ρ)V`:
`Σ√μ(Y) ≤ Σ√λ(ρ) + Σᵢ re Δ̃ᵢᵢ/(2√λᵢ) − (1+ε)⁻¹ Σᵢⱼ w(λᵢ,λⱼ)|Δ̃ᵢⱼ|²`. -/
theorem lemmaR_half_delta {ρ Y : Mat} (hρ : ρ.PosDef) (hY : Y.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ((1 + ε) • ρ - Y).PosSemidef) :
    Spectral.specSum Real.sqrt Y ≤ Spectral.specSum Real.sqrt ρ
      + ∑ i, (((hρ.1.eigenvectorUnitary : Mat)ᴴ * (Y - ρ) * (hρ.1.eigenvectorUnitary : Mat)) i i).re
          / (2 * √(hρ.1.eigenvalues i))
      - (1 + ε)⁻¹ * ∑ i, ∑ j, whalf (hρ.1.eigenvalues i) (hρ.1.eigenvalues j) *
          ‖((hρ.1.eigenvectorUnitary : Mat)ᴴ * (Y - ρ) * (hρ.1.eigenvectorUnitary : Mat)) i j‖ ^ 2 := by
  set V : Mat := (hρ.1.eigenvectorUnitary : Mat) with hVdef
  set l := hρ.1.eigenvalues with hldef
  set m := hY.1.eigenvalues with hmdef
  set Dt := Vᴴ * (Y - ρ) * V with hDtdef
  have hl : ∀ k, 0 < l k := hρ.eigenvalues_pos
  have hm : ∀ k, 0 ≤ m k := hY.eigenvalues_nonneg
  have hpi : 0 < π := Real.pi_pos
  set f : ℝ → ℝ := fun v => ∑ k, v ^ 2 * ((l k + v ^ 2)⁻¹ - (m k + v ^ 2)⁻¹) with hfdef
  set g1 : ℝ → ℝ := fun v => ∑ i, (Dt i i).re * (v ^ 2 / (l i + v ^ 2) ^ 2) with hg1def
  set g2 : ℝ → ℝ := fun v => ∑ i, ∑ j, ‖Dt i j‖ ^ 2 * wint (l i) (l j) v with hg2def
  have hfi : IntegrableOn f (Ioi 0) :=
    integrable_finsetSum _ fun k _ => integrableOn_v2_res_sub (hl k).le (hm k)
  have hg1i : IntegrableOn g1 (Ioi 0) :=
    integrable_finsetSum _ fun i _ => (integrableOn_I2 (hl i)).const_mul _
  have hg2i : IntegrableOn g2 (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_wint (hl i) (hl j)).const_mul _
  have hmono : ∫ v in Ioi (0:ℝ), f v ≤ ∫ v in Ioi (0:ℝ), (g1 v - (1 + ε)⁻¹ * g2 v) :=
    setIntegral_mono_on hfi (hg1i.sub (hg2i.const_mul _)) measurableSet_Ioi
      (fun v hv => pathwise hρ hY hε hle hv)
  have hF : (2 / π) * ∫ v in Ioi (0:ℝ), f v =
      Spectral.specSum Real.sqrt Y - Spectral.specSum Real.sqrt ρ := by
    rw [Spectral.specSum_of_isHermitian hY.1, Spectral.specSum_of_isHermitian hρ.1,
      ← Finset.sum_sub_distrib, hfdef, integral_finsetSum _
        (fun k _ => integrableOn_v2_res_sub (hl k).le (hm k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sqrt_sub_sqrt_eq_integral (hl k).le (hm k)]
  have hG : (2 / π) * ∫ v in Ioi (0:ℝ), (g1 v - (1 + ε)⁻¹ * g2 v) =
      ∑ i, (Dt i i).re / (2 * √(l i)) -
        (1 + ε)⁻¹ * ∑ i, ∑ j, whalf (l i) (l j) * ‖Dt i j‖ ^ 2 := by
    rw [integral_sub hg1i (hg2i.const_mul _), integral_const_mul, mul_sub, hg1def, hg2def,
      integral_finsetSum _ (fun i _ => (integrableOn_I2 (hl i)).const_mul _),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        (integrableOn_wint (hl i) (hl j)).const_mul _)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, mul_left_comm, deriv_sqrt_eq_integral (hl i)]
      ring
    · rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (integrableOn_wint (hl i) (hl j)).const_mul _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, mul_left_comm, weight_integral (hl i) (hl j)]
      ring
  have h2 := mul_le_mul_of_nonneg_left hmono (by positivity : (0:ℝ) ≤ 2 / π)
  rw [hF, hG] at h2
  linarith

/-- `P = Mᴴ (Σᵢ λᵢ^{-1/2} vᵢvᵢᴴ) M` (eigenvector form, `λ, v` of `ρ = MMᴴ`). -/
def Phalf (M : Mat) (h : (M * Mᴴ).IsHermitian) : Mat :=
  Mᴴ * ((h.eigenvectorUnitary : Mat) * diagonal (fun i => (((√(h.eigenvalues i))⁻¹ : ℝ) : ℂ)) *
    (h.eigenvectorUnitary : Mat)ᴴ) * M

/-- `C̃′ᵢⱼ = (Vᴴ M C′ Mᴴ V)ᵢⱼ / √(λᵢλⱼ)`: `C′` in the eigenframe of `ρ = MMᴴ`. -/
def Ctil (M C : Mat) (h : (M * Mᴴ).IsHermitian) (i j : Fin d) : ℂ :=
  ((h.eigenvectorUnitary : Mat)ᴴ * (M * C * Mᴴ) * (h.eigenvectorUnitary : Mat)) i j /
    ((√(h.eigenvalues i) * √(h.eigenvalues j) : ℝ) : ℂ)

/-- **Lemma R at α = ½ (plan form).** `ρ = MMᴴ ≻ 0`, `Y = M(1+C′)Mᴴ`, `−ε ⪯ C′ ⪯ ε`, `ε ≤ 1`:
`Σ√μ(Y) ≤ Σ√λ(ρ) + ½ re tr(P C′) − (1+ε)⁻¹ Σᵢⱼ w(λᵢ,λⱼ) λᵢλⱼ ‖C̃′ᵢⱼ‖²`. -/
theorem lemmaR_half {M C : Mat} (hρ : (M * Mᴴ).PosDef) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hlo : (C + ε • (1 : Mat)).PosSemidef) (hhi : (ε • (1 : Mat) - C).PosSemidef) :
    Spectral.specSum Real.sqrt (M * (1 + C) * Mᴴ) ≤ Spectral.specSum Real.sqrt (M * Mᴴ)
      + (1 / 2) * (Phalf M hρ.1 * C).trace.re
      - (1 + ε)⁻¹ * ∑ i, ∑ j, whalf (hρ.1.eigenvalues i) (hρ.1.eigenvalues j) *
          (hρ.1.eigenvalues i * hρ.1.eigenvalues j) * ‖Ctil M C hρ.1 i j‖ ^ 2 := by
  set V : Mat := (hρ.1.eigenvectorUnitary : Mat) with hVdef
  set l := hρ.1.eigenvalues with hldef
  have hl : ∀ k, 0 < l k := hρ.eigenvalues_pos
  have hYd : M * (1 + C) * Mᴴ - M * Mᴴ = M * C * Mᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; abel
  have h1C : (1 + C).PosSemidef := by
    have e : 1 + C = (C + ε • (1 : Mat)) + (1 - ε) • (1 : Mat) := by
      rw [sub_smul, one_smul]; abel
    rw [e]; exact hlo.add (PosSemidef.one.smul (by linarith))
  have hY : (M * (1 + C) * Mᴴ).PosSemidef := h1C.mul_mul_conjTranspose_same M
  have hle : ((1 + ε) • (M * Mᴴ) - M * (1 + C) * Mᴴ).PosSemidef := by
    have e : (1 + ε) • (M * Mᴴ) - M * (1 + C) * Mᴴ = M * (ε • (1 : Mat) - C) * Mᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, add_smul, one_smul]
      abel
    rw [e]; exact hhi.mul_mul_conjTranspose_same M
  have h := lemmaR_half_delta hρ hY hε hle
  rw [hYd] at h
  refine h.trans_eq ?_
  congr 2
  · -- linear term
    have e : (Phalf M hρ.1 * C).trace =
        (M * C * Mᴴ * (V * diagonal (fun i => (((√(l i))⁻¹ : ℝ) : ℂ)) * Vᴴ)).trace := by
      unfold Phalf
      rw [← hVdef, ← hldef, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, Route2.re_trace_mul_conj_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsi := Real.sqrt_pos.2 (hl i)
    have hsj := Real.sqrt_pos.2 (hl j)
    unfold Ctil
    rw [← hVdef, ← hldef, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hsi hsj)]
    rw [mul_assoc (whalf (l i) (l j))]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (hl i).le, Real.sq_sqrt (hl j).le]
    have := (hl i).ne'
    have := (hl j).ne'
    field_simp

end MatrixPart

end Od

#print axioms Od.weight_integral
#print axioms Od.sqrt_sub_sqrt_eq_integral
#print axioms Od.whalf_mul_ge
#print axioms Od.lemmaR_half_delta
#print axioms Od.lemmaR_half
