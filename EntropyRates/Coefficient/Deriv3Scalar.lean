import EntropyRates.Coefficient.BulkLabels
import RqcLean.Analysis.Monotone

/-!
# Helpers for `Coefficient/Deriv3.lean`, part a: scalar bounds (Lemma 5.3 of rate_note2, l. 510–582)

* one-variable Taylor bounds: `d3_taylorA` (`(1+u)³log(1+u)`, `0 ≤ R ≤ u⁴/(4(1−e))`), `d3_taylor2`
  (`(1+u)²log(1+u)`, `−u⁴/(12(1−e)²) ≤ R ≤ 0`); `(1+x)log(1+x)` is `CChannel.pm1F_bounds`;
* scalar pointwise bounds (all variables real, `e ≤ 1/33`): `d3_ptA`, `d3_ptB`, `d3_ptC`, `d3_ptE`,
  `d3_ptD` — the integrand minus an explicit degree-`≤ 3` polynomial is bounded by `e²` times a
  degree-2 expression (`u = C̃₀₀`, `w = C̃₁₁`, `s = C̃₂₂`, `a = |C̃₀₁|²`, `b = |C̃₀₂|² + |C̃₁₂|²`,
  `|uw − a| ≤ e²` from the column norms). The Haar integration is in `Coefficient/Deriv3Haar.lean`.
-/

open MeasureTheory Matrix Rqc Real
noncomputable section
namespace Rate2

macro "d3conv" : tactic => `(tactic| first | rfl | (funext y; simp; done) | (funext y; simp; ring1) | ring1 | (simp only [Pi.pow_apply]; field_simp; ring1) | (simp only [Pi.pow_apply]; field_simp; done) | (field_simp; ring1) | (field_simp; done) | (simp; ring1) | (simp; done) | (simp; field_simp; ring1))

/-! ## One-variable Taylor bounds -/

private theorem d3_hlog {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
  have := ((hasDerivAt_id' x).const_add 1).log hx.ne'
  simpa using this

/-- `d/dx [(1+x)^n log(1+x)] = n(1+x)^{n-1} log(1+x) + (1+x)^{n-1}` for `n = 1, 2, 3` -/
private theorem d3_hpl1 {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
  have hx0 := hx.ne'
  have := (((hasDerivAt_id' x).const_add 1)).mul (d3_hlog hx)
  convert this using 1
  all_goals d3conv

private theorem d3_hpl2 {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => (1 + y) ^ 2 * Real.log (1 + y))
      (2 * ((1 + x) * Real.log (1 + x)) + (1 + x)) x := by
  have hx0 := hx.ne'
  have := (((hasDerivAt_id' x).const_add 1).pow 2).mul (d3_hlog hx)
  convert this using 1
  all_goals d3conv

private theorem d3_hpl3 {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => (1 + y) ^ 3 * Real.log (1 + y))
      (3 * ((1 + x) ^ 2 * Real.log (1 + x)) + (1 + x) ^ 2) x := by
  have hx0 := hx.ne'
  have := (((hasDerivAt_id' x).const_add 1).pow 3).mul (d3_hlog hx)
  convert this using 1
  all_goals d3conv

/-- `(1+x) log(1+x) − x ≤ x²/(2(1−e))` for `x ≥ −e` -/
private theorem d3_plog_le {e x : ℝ} (he : e < 1) (he0 : 0 ≤ e) (hx : -e ≤ x) :
    (1 + x) * Real.log (1 + x) - x ≤ x ^ 2 / (2 * (1 - e)) := by
  have h1e : 0 < 1 - e := by linarith
  have h1e0 : 1 - e ≠ 0 := h1e.ne'
  have hpos : ∀ y, -e ≤ y → 0 < 1 + y := fun y hy => by linarith
  have key : 0 ≤ x ^ 2 / (2 * (1 - e)) - ((1 + x) * Real.log (1 + x) - x) := by
    refine Rqc.nonneg_of_deriv2_nonneg (a := -e) (by linarith)
      (f := fun y => y ^ 2 / (2 * (1 - e)) - ((1 + y) * Real.log (1 + y) - y))
      (f1 := fun y => y / (1 - e) - Real.log (1 + y))
      (f2 := fun y => 1 / (1 - e) - 1 / (1 + y)) ?_ ?_ ?_ (by simp) (by simp) hx
    · intro y hy
      have := (hpos y hy).ne'
      have := ((hasDerivAt_pow 2 y).div_const (2 * (1 - e))).sub
        ((d3_hpl1 (hpos y hy)).sub (hasDerivAt_id' y))
      convert this using 1
      all_goals d3conv
    · intro y hy
      have := (hpos y hy).ne'
      have := ((hasDerivAt_id' y).div_const (1 - e)).sub (d3_hlog (hpos y hy))
      convert this using 1
    · intro y hy
      have : 1 / (1 + y) ≤ 1 / (1 - e) := one_div_le_one_div_of_le h1e (by linarith)
      linarith
  linarith

/-- `x − log(1+x) ≤ x²/(2(1−e)²)` for `x ≥ −e` -/
private theorem d3_sub_log_le {e x : ℝ} (he : e < 1) (he0 : 0 ≤ e) (hx : -e ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 / (2 * (1 - e) ^ 2) := by
  have h1e : 0 < 1 - e := by linarith
  have h1e0 : 1 - e ≠ 0 := h1e.ne'
  have hpos : ∀ y, -e ≤ y → 0 < 1 + y := fun y hy => by linarith
  have key : 0 ≤ x ^ 2 / (2 * (1 - e) ^ 2) - (x - Real.log (1 + x)) := by
    refine Rqc.nonneg_of_deriv2_nonneg (a := -e) (by linarith)
      (f := fun y => y ^ 2 / (2 * (1 - e) ^ 2) - (y - Real.log (1 + y)))
      (f1 := fun y => y / (1 - e) ^ 2 - (1 - 1 / (1 + y)))
      (f2 := fun y => 1 / (1 - e) ^ 2 - 1 / (1 + y) ^ 2) ?_ ?_ ?_ (by simp) (by simp) hx
    · intro y hy
      have := (hpos y hy).ne'
      have := ((hasDerivAt_pow 2 y).div_const (2 * (1 - e) ^ 2)).sub
        ((hasDerivAt_id' y).sub (d3_hlog (hpos y hy)))
      convert this using 1
      all_goals d3conv
    · intro y hy
      have := (hpos y hy).ne'
      have h1 : HasDerivAt (fun z => 1 + z) 1 y := (hasDerivAt_id' y).const_add 1
      have := ((hasDerivAt_id' y).div_const ((1 - e) ^ 2)).sub
        ((hasDerivAt_const y (1 : ℝ)).sub (h1.inv (hpos y hy).ne'))
      convert this using 1 <;> d3conv
    · intro y hy
      have h1y : 1 - e < 1 + y := by linarith
      have : 1 / (1 + y) ^ 2 ≤ 1 / (1 - e) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1e.le h1y.le 2)
      linarith
  linarith

/-- `Φ_a`: `0 ≤ (1+u)³log(1+u) − u − (5/2)u² − (11/6)u³ ≤ u⁴/(4(1−e))` for `|u| ≤ e < 1` -/
theorem d3_taylorA {e u : ℝ} (he : e < 1) (hu : |u| ≤ e) :
    0 ≤ (1 + u) ^ 3 * Real.log (1 + u) - u - 5 / 2 * u ^ 2 - 11 / 6 * u ^ 3
      ∧ (1 + u) ^ 3 * Real.log (1 + u) - u - 5 / 2 * u ^ 2 - 11 / 6 * u ^ 3
        ≤ u ^ 4 / (4 * (1 - e)) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have hue : -e ≤ u := (abs_le.1 hu).1
  have hpos : ∀ x, -e ≤ x → 0 < 1 + x := fun x hx => by linarith
  have h1e : 0 < 1 - e := by linarith
  have hd1 : ∀ x, -e ≤ x → HasDerivAt
      (fun y => (1 + y) ^ 3 * Real.log (1 + y) - y - 5 / 2 * y ^ 2 - 11 / 6 * y ^ 3)
      (3 * ((1 + x) ^ 2 * Real.log (1 + x)) + (1 + x) ^ 2 - 1 - 5 * x - 11 / 2 * x ^ 2) x := by
    intro x hx
    have := (((d3_hpl3 (hpos x hx)).sub (hasDerivAt_id' x)).sub
      ((hasDerivAt_pow 2 x).const_mul (5 / 2))).sub ((hasDerivAt_pow 3 x).const_mul (11 / 6))
    convert this using 1
    all_goals d3conv
  have hd2 : ∀ x, -e ≤ x → HasDerivAt
      (fun y => 3 * ((1 + y) ^ 2 * Real.log (1 + y)) + (1 + y) ^ 2 - 1 - 5 * y - 11 / 2 * y ^ 2)
      (6 * ((1 + x) * Real.log (1 + x) - x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + x)) x := by
      have := ((hasDerivAt_id' x).const_add 1).pow 2
      convert this using 1
      all_goals d3conv
    have := ((((d3_hpl2 (hpos x hx)).const_mul 3).add h1).sub_const 1 |>.sub
      ((hasDerivAt_id' x).const_mul 5)).sub ((hasDerivAt_pow 2 x).const_mul (11 / 2))
    convert this using 1
    all_goals d3conv
  constructor
  · refine Rqc.nonneg_of_deriv2_nonneg (a := -e) (by linarith) hd1 hd2 ?_ (by simp) (by simp) hue
    intro x hx
    have h1x := hpos x hx.le
    have := Real.one_sub_inv_le_log_of_pos h1x
    have : x ≤ (1 + x) * Real.log (1 + x) := by
      have e1 : (1 + x) * (1 - (1 + x)⁻¹) = x := by field_simp; ring
      nlinarith
    linarith
  · set K : ℝ := 1 / (4 * (1 - e)) with hK
    have key : 0 ≤ K * u ^ 4
        - ((1 + u) ^ 3 * Real.log (1 + u) - u - 5 / 2 * u ^ 2 - 11 / 6 * u ^ 3) := by
      refine Rqc.nonneg_of_deriv2_nonneg (a := -e) (by linarith)
        (f1 := fun x => K * (4 * x ^ 3)
          - (3 * ((1 + x) ^ 2 * Real.log (1 + x)) + (1 + x) ^ 2 - 1 - 5 * x - 11 / 2 * x ^ 2))
        (f2 := fun x => K * (4 * (3 * x ^ 2)) - 6 * ((1 + x) * Real.log (1 + x) - x))
        (fun x hx => ((hasDerivAt_pow 4 x).const_mul K).sub (hd1 x hx) |>.congr_deriv (by simp))
        (fun x hx => (((hasDerivAt_pow 3 x).const_mul 4).const_mul K).sub (hd2 x hx)
          |>.congr_deriv (by simp)) ?_ (by simp) (by simp) hue
      intro x hx
      have := d3_plog_le he he0 hx.le
      have : K * (4 * (3 * x ^ 2)) = 6 * (x ^ 2 / (2 * (1 - e))) := by
        rw [hK]; field_simp; ring
      linarith
    have : K * u ^ 4 = u ^ 4 / (4 * (1 - e)) := by rw [hK]; field_simp
    linarith

/-- `φ₂`: `−u⁴/(12(1−e)²) ≤ (1+u)²log(1+u) − u − (3/2)u² − u³/3 ≤ 0` for `|u| ≤ e < 1` -/
theorem d3_taylor2 {e u : ℝ} (he : e < 1) (hu : |u| ≤ e) :
    -(u ^ 4 / (12 * (1 - e) ^ 2)) ≤ (1 + u) ^ 2 * Real.log (1 + u) - u - 3 / 2 * u ^ 2 - u ^ 3 / 3
      ∧ (1 + u) ^ 2 * Real.log (1 + u) - u - 3 / 2 * u ^ 2 - u ^ 3 / 3 ≤ 0 := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have hue : -e ≤ u := (abs_le.1 hu).1
  have hpos : ∀ x, -e ≤ x → 0 < 1 + x := fun x hx => by linarith
  have h1e : 0 < 1 - e := by linarith
  have hd1 : ∀ x, -e ≤ x → HasDerivAt
      (fun y => (1 + y) ^ 2 * Real.log (1 + y) - y - 3 / 2 * y ^ 2 - y ^ 3 / 3)
      (2 * ((1 + x) * Real.log (1 + x)) + (1 + x) - 1 - 3 * x - x ^ 2) x := by
    intro x hx
    have := (((d3_hpl2 (hpos x hx)).sub (hasDerivAt_id' x)).sub
      ((hasDerivAt_pow 2 x).const_mul (3 / 2))).sub ((hasDerivAt_pow 3 x).div_const 3)
    convert this using 1
    all_goals d3conv
  have hd2 : ∀ x, -e ≤ x → HasDerivAt
      (fun y => 2 * ((1 + y) * Real.log (1 + y)) + (1 + y) - 1 - 3 * y - y ^ 2)
      (2 * (Real.log (1 + x) - x)) x := by
    intro x hx
    have := (((((d3_hpl1 (hpos x hx)).const_mul 2).add ((hasDerivAt_id' x).const_add 1)).sub_const 1).sub
      ((hasDerivAt_id' x).const_mul 3)).sub (hasDerivAt_pow 2 x)
    convert this using 1
    all_goals d3conv
  constructor
  · set K : ℝ := 1 / (12 * (1 - e) ^ 2) with hK
    have key : 0 ≤ K * u ^ 4
        + ((1 + u) ^ 2 * Real.log (1 + u) - u - 3 / 2 * u ^ 2 - u ^ 3 / 3) := by
      refine Rqc.nonneg_of_deriv2_nonneg (a := -e) (by linarith)
        (f1 := fun x => K * (4 * x ^ 3)
          + (2 * ((1 + x) * Real.log (1 + x)) + (1 + x) - 1 - 3 * x - x ^ 2))
        (f2 := fun x => K * (4 * (3 * x ^ 2)) + 2 * (Real.log (1 + x) - x))
        (fun x hx => ((hasDerivAt_pow 4 x).const_mul K).add (hd1 x hx) |>.congr_deriv (by simp))
        (fun x hx => (((hasDerivAt_pow 3 x).const_mul 4).const_mul K).add (hd2 x hx)
          |>.congr_deriv (by simp)) ?_ (by simp) (by simp) hue
      intro x hx
      have := d3_sub_log_le he he0 hx.le
      have : K * (4 * (3 * x ^ 2)) = 2 * (x ^ 2 / (2 * (1 - e) ^ 2)) := by
        rw [hK]; field_simp; ring
      linarith
    have : K * u ^ 4 = u ^ 4 / (12 * (1 - e) ^ 2) := by rw [hK]; field_simp
    linarith
  · have key : 0 ≤ -((1 + u) ^ 2 * Real.log (1 + u) - u - 3 / 2 * u ^ 2 - u ^ 3 / 3) := by
      refine Rqc.nonneg_of_deriv2_nonneg (a := -e) (by linarith)
        (f1 := fun x => -(2 * ((1 + x) * Real.log (1 + x)) + (1 + x) - 1 - 3 * x - x ^ 2))
        (f2 := fun x => -(2 * (Real.log (1 + x) - x)))
        (fun x hx => (hd1 x hx).neg) (fun x hx => (hd2 x hx).neg) ?_ (by simp) (by simp) hue
      intro x hx
      have := Real.log_le_sub_one_of_pos (hpos x hx.le)
      linarith
    linarith


/-! ## Scalar pointwise bounds -/

/-- `|uw − |c|²| ≤ e²` and `≤ (u² + w²)/2 + |c|²` from the column norms `u² + |c|² ≤ e²`, `w² + |c|² ≤ e²` -/
theorem d3_delta {e u w a : ℝ} (ha : 0 ≤ a) (hua : u ^ 2 + a ≤ e ^ 2) (hwa : w ^ 2 + a ≤ e ^ 2) :
    |u * w - a| ≤ e ^ 2 ∧ |u * w - a| ≤ (u ^ 2 + w ^ 2) / 2 + a := by
  have h1 : 2 * (u * w) ≤ u ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (u - w)]
  have h2 : -(u ^ 2 + w ^ 2) ≤ 2 * (u * w) := by nlinarith [sq_nonneg (u + w)]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- `Φ_a`, pointwise -/
theorem d3_ptA {e u : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) :
    0 ≤ (1 + u) ^ 3 * Real.log (1 + u) - (u + 5 / 2 * u ^ 2 + 11 / 6 * u ^ 3)
      ∧ (1 + u) ^ 3 * Real.log (1 + u) - (u + 5 / 2 * u ^ 2 + 11 / 6 * u ^ 3)
        ≤ e ^ 2 / (4 * (1 - e)) * u ^ 2 := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨h1, h2⟩ := d3_taylorA (by linarith : e < 1) hu
  have hu2 : u ^ 2 ≤ e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h4 : u ^ 4 ≤ e ^ 2 * u ^ 2 := by nlinarith [sq_nonneg u]
  have : u ^ 4 / (4 * (1 - e)) ≤ e ^ 2 / (4 * (1 - e)) * u ^ 2 := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h4 (by linarith)
  constructor <;> linarith

/-- small powers of `e ≤ 1/33` -/
theorem d3_epow {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 33) :
    e ^ 2 ≤ 1 / 33 * e ∧ e ^ 3 ≤ 1 / 33 * e ^ 2 ∧ e ^ 4 ≤ 1 / 1089 * e ^ 2 := by
  have h2 : e ^ 2 ≤ 1 / 33 * e := by nlinarith
  have h3 : e ^ 3 ≤ 1 / 33 * e ^ 2 := by
    have := mul_le_mul_of_nonneg_left he (sq_nonneg e)
    calc e ^ 3 = e ^ 2 * e := by ring
      _ ≤ e ^ 2 * (1 / 33) := this
      _ = _ := by ring
  have h4 : e ^ 4 ≤ 1 / 1089 * e ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg e)
    have h' : e ^ 2 * (1 / 33 * e) ≤ e ^ 2 * (1 / 33 * (1 / 33)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg e)
    calc e ^ 4 = e ^ 2 * e ^ 2 := by ring
      _ ≤ _ := this.trans h'
      _ = _ := by ring
  exact ⟨h2, h3, h4⟩

theorem d3_pow4 {e u : ℝ} (hu : |u| ≤ e) : u ^ 4 ≤ e ^ 2 * u ^ 2 ∧ u ^ 2 ≤ e ^ 2 := by
  have hue2 : u ^ 2 ≤ e ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  refine ⟨?_, hue2⟩
  calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
    _ ≤ e ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hue2 (sq_nonneg u)

theorem d3_C_t3 {e u a F1 : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (ha : 0 ≤ a)
    (hF0 : 0 ≤ F1) (hF1 : F1 ≤ u ^ 4 / (12 * (1 - e))) :
    |a * (u ^ 2 / 2 - u ^ 3 / 6 + F1)| ≤ 0.5052 * (e ^ 2 * a) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨he2, he3, he4⟩ := d3_epow he0 he
  obtain ⟨hu4, hue2⟩ := d3_pow4 hu
  rw [abs_mul, abs_of_nonneg ha]
  have hu3 : |u ^ 3| ≤ e ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 3
  obtain ⟨h31, h32⟩ := abs_le.1 hu3
  have hF1e : F1 ≤ e ^ 2 * (1 / 11000) := by
    refine hF1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : e ^ 2 * u ^ 2 ≤ e ^ 2 * e ^ 2 := mul_le_mul_of_nonneg_left hue2 (sq_nonneg e)
    nlinarith
  have hin : |u ^ 2 / 2 - u ^ 3 / 6 + F1| ≤ 0.5052 * e ^ 2 := by
    have := sq_nonneg u
    have := sq_nonneg e
    rw [abs_le]; constructor <;> linarith
  calc a * |u ^ 2 / 2 - u ^ 3 / 6 + F1| ≤ a * (0.5052 * e ^ 2) := mul_le_mul_of_nonneg_left hin ha
    _ = 0.5052 * (e ^ 2 * a) := by ring

theorem d3_C_t1 {e u w R2 : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e)
    (hR1 : -(u ^ 4 / (12 * (1 - e) ^ 2)) ≤ R2) (hR2 : R2 ≤ 0) :
    |(1 + w) * R2| ≤ 0.09132 * (e ^ 2 * u ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨hu4, -⟩ := d3_pow4 hu
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have hc1 : (1 + e) / (12 * (1 - e) ^ 2) ≤ 0.09132 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + w)]
  have hR2abs : |R2| ≤ u ^ 4 / (12 * (1 - e) ^ 2) := by
    rw [abs_le]; constructor <;> linarith [div_nonneg (by positivity : (0 : ℝ) ≤ u ^ 4)
      (by positivity : (0 : ℝ) ≤ 12 * (1 - e) ^ 2)]
  calc (1 + w) * |R2| ≤ (1 + e) * (u ^ 4 / (12 * (1 - e) ^ 2)) :=
        mul_le_mul (by linarith) hR2abs (abs_nonneg _) (by linarith)
    _ = (1 + e) / (12 * (1 - e) ^ 2) * u ^ 4 := by ring
    _ ≤ 0.09132 * (e ^ 2 * u ^ 2) := mul_le_mul hc1 hu4 (by positivity) (by norm_num)

/-- `Φ_c`, pointwise: `(1+u)²π₁ log(1+u)` with `π₁ = 1 + w − |c|²/(1+u)` -/
theorem d3_ptC {e u w a : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e) (ha : 0 ≤ a) :
    |(1 + u) ^ 2 * (1 + w - a / (1 + u)) * Real.log (1 + u)
        - (u + 3 / 2 * u ^ 2 + u ^ 3 / 3 + u * w + 3 / 2 * (u ^ 2 * w) - u * a)|
      ≤ e ^ 2 * (0.4247 * u ^ 2 + 0.5052 * a) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have h1u : 0 < 1 + u := by linarith [(abs_le.1 hu).1]
  obtain ⟨hR2a, hR2b⟩ := d3_taylor2 (by linarith : e < 1) hu
  obtain ⟨hF1a, hF1b⟩ := CChannel.pm1F_bounds (by linarith : e < 1) hu
  have t1 := d3_C_t1 he hu hw hR2a hR2b
  have t3 := d3_C_t3 he hu ha hF1a hF1b
  have t2 : |u ^ 3 * w / 3| ≤ 1 / 3 * (e ^ 2 * u ^ 2) := by
    have : |u * w| ≤ e ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hu hw (abs_nonneg _) he0
    rw [show u ^ 3 * w / 3 = 1 / 3 * (u ^ 2 * (u * w)) by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_of_nonneg (sq_nonneg u)]
    have := mul_le_mul_of_nonneg_left this (sq_nonneg u)
    linarith
  have hid : (1 + u) ^ 2 * (1 + w - a / (1 + u)) * Real.log (1 + u)
        - (u + 3 / 2 * u ^ 2 + u ^ 3 / 3 + u * w + 3 / 2 * (u ^ 2 * w) - u * a)
      = (1 + w) * ((1 + u) ^ 2 * Real.log (1 + u) - u - 3 / 2 * u ^ 2 - u ^ 3 / 3)
        + u ^ 3 * w / 3 - a * (u ^ 2 / 2 - u ^ 3 / 6 + CChannel.pm1F u) := by
    have : (1 + u) ^ 2 * (1 + w - a / (1 + u)) = (1 + w) * (1 + u) ^ 2 - a * (1 + u) := by
      field_simp
    rw [this, CChannel.pm1F]; ring
  rw [hid]
  have hsum := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    |>.trans (add_le_add (add_le_add t1 t2) t3)
  refine hsum.trans (le_of_eq_of_le rfl ?_)
  nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg u)]

/-- `|v| ≤ (34/33) e` and `0 ≤ v² + vw + w² ≤ 3((34/33)e)²` for `v = w + δ` -/
theorem d3_v_bounds {e w δ : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 33) (hw : |w| ≤ e) (hδ : |δ| ≤ e ^ 2) :
    |w + δ| ≤ 34 / 33 * e ∧ 0 ≤ (w + δ) ^ 2 + (w + δ) * w + w ^ 2
      ∧ (w + δ) ^ 2 + (w + δ) * w + w ^ 2 ≤ 3 * (34 / 33 * e) ^ 2 := by
  have he2 : e ^ 2 ≤ 1 / 33 * e := by nlinarith
  have hv : |w + δ| ≤ 34 / 33 * e := (abs_add_le _ _).trans (by linarith)
  have hv2 : (w + δ) ^ 2 ≤ (34 / 33 * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hw2 : w ^ 2 ≤ (34 / 33 * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw.trans (by linarith)) 2
  refine ⟨hv, by nlinarith [sq_nonneg (w + δ + w), sq_nonneg (w + δ), sq_nonneg w], ?_⟩
  nlinarith [sq_nonneg (w + δ - w)]

/-- `|u (v² − w² − uw²)/(1+u)| ≤ e²((67/32)|δ| + (33/32) w²)`, `v = w + δ` -/
theorem d3_E_rho {e u w δ : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e)
    (hδ : |δ| ≤ e ^ 2) :
    |u * ((w + δ) ^ 2 - w ^ 2 - u * w ^ 2) / (1 + u)| ≤ e ^ 2 * (67 / 32 * |δ| + 33 / 32 * w ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have h1u : 0 < 1 + u := by linarith
  have he2 : e ^ 2 ≤ 1 / 33 * e := by nlinarith
  have hX : |(w + δ) ^ 2 - w ^ 2 - u * w ^ 2| ≤ |δ| * (2 * e + e ^ 2) + e * w ^ 2 := by
    have e1 : (w + δ) ^ 2 - w ^ 2 - u * w ^ 2 = δ * (2 * w + δ) - u * w ^ 2 := by ring
    rw [e1]
    have h2 : |2 * w + δ| ≤ 2 * e + e ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]; linarith
    have h3 : |u * w ^ 2| ≤ e * w ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg w)]; exact mul_le_mul_of_nonneg_right hu (sq_nonneg w)
    refine (abs_sub _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  rw [abs_div, abs_mul, abs_of_pos h1u]
  have hnum : |u| * |(w + δ) ^ 2 - w ^ 2 - u * w ^ 2| ≤ e * (|δ| * (2 * e + e ^ 2) + e * w ^ 2) :=
    mul_le_mul hu hX (abs_nonneg _) he0
  rw [div_le_iff₀ h1u]
  refine hnum.trans ?_
  have hδ0 := abs_nonneg δ
  have hw0 := sq_nonneg w
  have k1 : e * (|δ| * (2 * e + e ^ 2) + e * w ^ 2) = e ^ 2 * (|δ| * (2 + e) + w ^ 2) := by ring
  rw [k1]
  have k2 : |δ| * (2 + e) + w ^ 2 ≤ (67 / 32 * |δ| + 33 / 32 * w ^ 2) * (1 + u) := by
    nlinarith [mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ 1 / 33 - e),
      mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ u + e), mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ u + e)]
  calc e ^ 2 * (|δ| * (2 + e) + w ^ 2) ≤ e ^ 2 * ((67 / 32 * |δ| + 33 / 32 * w ^ 2) * (1 + u)) :=
        mul_le_mul_of_nonneg_left k2 (sq_nonneg e)
    _ = _ := by ring

/-- `Ψ_e`, pointwise: `(1+u)π₁²` with `π₁ = 1 + w − |c|²/(1+u)` -/
theorem d3_ptE {e u w a : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e) (ha : 0 ≤ a)
    (hua : u ^ 2 + a ≤ e ^ 2) (hwa : w ^ 2 + a ≤ e ^ 2) :
    |(1 + u) * (1 + w - a / (1 + u)) * (1 + w - a / (1 + u))
        - (1 + u + 2 * w + 2 * (u * w) - 2 * a + w ^ 2 + w ^ 2 * u - 2 * (w * a))|
      ≤ e ^ 2 * (3.094 * ((u ^ 2 + w ^ 2) / 2 + a) + 1.032 * w ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have h1u : 0 < 1 + u := by linarith [(abs_le.1 hu).1]
  obtain ⟨hδ, hδD⟩ := d3_delta ha hua hwa
  set δ := u * w - a with hδdef
  have hid : (1 + u) * (1 + w - a / (1 + u)) * (1 + w - a / (1 + u))
        - (1 + u + 2 * w + 2 * (u * w) - 2 * a + w ^ 2 + w ^ 2 * u - 2 * (w * a))
      = δ ^ 2 - u * ((w + δ) ^ 2 - w ^ 2 - u * w ^ 2) / (1 + u) := by
    rw [hδdef]; field_simp; ring
  rw [hid]
  have hρ := d3_E_rho he hu hw hδ
  have hδ2 : δ ^ 2 ≤ e ^ 2 * |δ| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg δ)]
  have hw0 := mul_nonneg (sq_nonneg e) (sq_nonneg w)
  have hD : e ^ 2 * |δ| ≤ e ^ 2 * ((u ^ 2 + w ^ 2) / 2 + a) := mul_le_mul_of_nonneg_left hδD (sq_nonneg e)
  nlinarith [mul_nonneg (sq_nonneg e) (abs_nonneg δ)]

/-- `|v³/(1+u) − w³| ≤ (33/32)(3((34/33)e)²|δ| + e²w²)`, `v = w + δ` -/
theorem d3_B_cubic {e u w δ : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e)
    (hδ : |δ| ≤ e ^ 2) :
    |(w + δ) ^ 3 / (1 + u) - w ^ 3| ≤ 33 / 32 * (3 * (34 / 33 * e) ^ 2 * |δ| + e ^ 2 * w ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have h1u : 0 < 1 + u := by linarith
  obtain ⟨-, hq0, hq1⟩ := d3_v_bounds he0 he hw hδ
  have e1 : (w + δ) ^ 3 / (1 + u) - w ^ 3
      = (δ * ((w + δ) ^ 2 + (w + δ) * w + w ^ 2) - u * w * w ^ 2) / (1 + u) := by
    field_simp; ring
  rw [e1, abs_div, abs_of_pos h1u, div_le_iff₀ h1u]
  have hn1 : |δ * ((w + δ) ^ 2 + (w + δ) * w + w ^ 2)| ≤ |δ| * (3 * (34 / 33 * e) ^ 2) := by
    rw [abs_mul, abs_of_nonneg hq0]; exact mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
  have hn2 : |u * w * w ^ 2| ≤ e ^ 2 * w ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), sq e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hu hw (abs_nonneg _) he0) (sq_nonneg w)
  have hN := (abs_sub _ _).trans (add_le_add hn1 hn2)
  refine hN.trans ?_
  have hK0 : 0 ≤ |δ| * (3 * (34 / 33 * e) ^ 2) + e ^ 2 * w ^ 2 := by positivity
  nlinarith [mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ u + e)]

/-- the `(1+x)log(1+x)` remainder at `x = v/(1+u)`: `0 ≤ (1+u)²F(x) ≤ 0.0972 e² v²` -/
theorem d3_B_rem {e u v : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hv : |v| ≤ 34 / 33 * e) :
    0 ≤ (1 + u) ^ 2 * CChannel.pm1F (v / (1 + u))
      ∧ (1 + u) ^ 2 * CChannel.pm1F (v / (1 + u)) ≤ 0.09722 * (e ^ 2 * v ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have h1u : 0 < 1 + u := by linarith
  have hx : |v / (1 + u)| ≤ 17 / 16 * e := by
    rw [abs_div, abs_of_pos h1u, div_le_iff₀ h1u]
    nlinarith [mul_nonneg he0 (by linarith : (0 : ℝ) ≤ u + e)]
  obtain ⟨hF0, hF1⟩ := CChannel.pm1F_bounds (by linarith : 17 / 16 * e < 1) hx
  refine ⟨mul_nonneg (sq_nonneg _) hF0, ?_⟩
  set x := v / (1 + u) with hxdef
  have hx2 : x ^ 2 ≤ (17 / 16 * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hvx : (1 + u) ^ 2 * x ^ 2 = v ^ 2 := by rw [hxdef]; field_simp
  have h12 : 0 < 12 * (1 - 17 / 16 * e) := by linarith
  calc (1 + u) ^ 2 * CChannel.pm1F x ≤ (1 + u) ^ 2 * (x ^ 4 / (12 * (1 - 17 / 16 * e))) :=
        mul_le_mul_of_nonneg_left hF1 (sq_nonneg _)
    _ = v ^ 2 * x ^ 2 / (12 * (1 - 17 / 16 * e)) := by rw [← hvx]; ring
    _ ≤ v ^ 2 * (17 / 16 * e) ^ 2 / (12 * (1 - 17 / 16 * e)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (sq_nonneg v)) h12.le
    _ ≤ 0.09722 * (e ^ 2 * v ^ 2) := by
        rw [div_le_iff₀ h12]
        have := mul_nonneg (sq_nonneg e) (sq_nonneg v)
        nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 / 33 - e)]

/-- `Φ_b`, pointwise: `(1+u)² π₁ log π₁` with `π₁ = 1 + w − |c|²/(1+u)` -/
theorem d3_ptB {e u w a : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e) (ha : 0 ≤ a)
    (hua : u ^ 2 + a ≤ e ^ 2) (hwa : w ^ 2 + a ≤ e ^ 2) :
    |(1 + u) ^ 2 * ((1 + w - a / (1 + u)) * Real.log (1 + w - a / (1 + u)))
        - (w + 2 * (u * w) - a + u ^ 2 * w - u * a + w ^ 2 / 2 + w ^ 2 * u - w * a - w ^ 3 / 6)|
      ≤ e ^ 2 * (1.048 * ((u ^ 2 + w ^ 2) / 2 + a) + 0.367 * w ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  have h1u : 0 < 1 + u := by linarith [(abs_le.1 hu).1]
  obtain ⟨hδ, hδD⟩ := d3_delta ha hua hwa
  set δ := u * w - a with hδdef
  obtain ⟨hv, -, -⟩ := d3_v_bounds he0 he hw hδ
  have hx : 1 + w - a / (1 + u) = 1 + (w + δ) / (1 + u) := by rw [hδdef]; field_simp; ring
  rw [hx]
  have hF : (1 + (w + δ) / (1 + u)) * Real.log (1 + (w + δ) / (1 + u))
      = (w + δ) / (1 + u) + ((w + δ) / (1 + u)) ^ 2 / 2 - ((w + δ) / (1 + u)) ^ 3 / 6
        + CChannel.pm1F ((w + δ) / (1 + u)) := by rw [CChannel.pm1F]; ring
  rw [hF]
  have hid : (1 + u) ^ 2 * ((w + δ) / (1 + u) + ((w + δ) / (1 + u)) ^ 2 / 2
        - ((w + δ) / (1 + u)) ^ 3 / 6 + CChannel.pm1F ((w + δ) / (1 + u)))
        - (w + 2 * (u * w) - a + u ^ 2 * w - u * a + w ^ 2 / 2 + w ^ 2 * u - w * a - w ^ 3 / 6)
      = δ ^ 2 / 2 - ((w + δ) ^ 3 / (1 + u) - w ^ 3) / 6
        + (1 + u) ^ 2 * CChannel.pm1F ((w + δ) / (1 + u)) := by
    rw [hδdef]; field_simp; ring
  rw [hid]
  have hc := d3_B_cubic he hu hw hδ
  obtain ⟨hr0, hr1⟩ := d3_B_rem he hu hv
  have hδ2 : δ ^ 2 ≤ e ^ 2 * |δ| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  have hv2 : (w + δ) ^ 2 ≤ 2 * w ^ 2 + 2 * δ ^ 2 := by nlinarith [sq_nonneg (w - δ)]
  have he2 : e ^ 2 ≤ 1 / 1089 := by nlinarith
  have hδ0 := abs_nonneg δ
  have hA : e ^ 2 * |δ| ≤ e ^ 2 * ((u ^ 2 + w ^ 2) / 2 + a) :=
    mul_le_mul_of_nonneg_left hδD (sq_nonneg e)
  have hB : e ^ 2 * (w + δ) ^ 2 ≤ e ^ 2 * (2 * w ^ 2 + 2 / 1089 * |δ|) := by
    refine mul_le_mul_of_nonneg_left (hv2.trans ?_) (sq_nonneg e)
    nlinarith
  have h1 : |δ ^ 2 / 2 - ((w + δ) ^ 3 / (1 + u) - w ^ 3) / 6
        + (1 + u) ^ 2 * CChannel.pm1F ((w + δ) / (1 + u))|
      ≤ δ ^ 2 / 2 + |(w + δ) ^ 3 / (1 + u) - w ^ 3| / 6
        + (1 + u) ^ 2 * CChannel.pm1F ((w + δ) / (1 + u)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hr0]
    refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
    rw [abs_of_nonneg (by positivity), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  refine h1.trans ?_
  have k : (34 / 33 * e) ^ 2 = 1156 / 1089 * e ^ 2 := by ring
  rw [k] at hc
  have := mul_nonneg (sq_nonneg e) hδ0
  have := mul_nonneg (sq_nonneg e) (sq_nonneg w)
  linarith

/-- the quadratic-term remainder `ρ′` of `Φ_d` -/
theorem d3_D_rho {e s β b δ δ2 : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 33) (hs : |s| ≤ e) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 33 / 32 * b) (hβe : β ≤ 33 / 32 * e ^ 2) (hβb : |β - b| ≤ 33 / 32 * e * b)
    (hδ : |δ| ≤ e ^ 2) (hδ2 : |δ2| ≤ 67 / 33 * e) :
    |-2 * s * (β - b) + β ^ 2 + δ * s ^ 2 - 2 * δ2 * s * β + δ2 * β ^ 2|
      ≤ e ^ 2 * (7.379 * b + s ^ 2) := by
  have hb0 : 0 ≤ b := by linarith
  have t1 : |-2 * s * (β - b)| ≤ 33 / 16 * (e ^ 2 * b) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    have := mul_le_mul hs hβb (abs_nonneg _) he0
    nlinarith
  have t2 : β ^ 2 ≤ 1089 / 1024 * (e ^ 2 * b) := by
    have := mul_le_mul hβ1 hβe hβ0 (by positivity)
    nlinarith
  have t3 : |δ * s ^ 2| ≤ e ^ 2 * s ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; exact mul_le_mul_of_nonneg_right hδ (sq_nonneg s)
  have t4 : |2 * δ2 * s * β| ≤ 67 / 16 * (e ^ 2 * b) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hβ0]
    have h1 := mul_le_mul hδ2 hs (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hβ1 hβ0 (by positivity)
    nlinarith
  have t5 : |δ2 * β ^ 2| ≤ 67 / 1024 * (e ^ 2 * b) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    have h1 : |δ2| ≤ 67 / 1089 := by linarith
    have h2 := mul_le_mul h1 t2 (sq_nonneg _) (by norm_num)
    nlinarith [mul_nonneg (sq_nonneg e) hb0]
  have := mul_nonneg (sq_nonneg e) hb0
  calc _ ≤ |-2 * s * (β - b)| + β ^ 2 + |δ * s ^ 2| + |2 * δ2 * s * β| + |δ2 * β ^ 2| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl
          (abs_of_nonneg (sq_nonneg β)).le)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

/-- the cubic-term remainder of `Φ_d` -/
theorem d3_D_cub {e s β b x δ2 : ℝ} (he0 : 0 ≤ e) (hs : |s| ≤ e) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 33 / 32 * b) (hx : |x| ≤ 33 / 32 * e) (hδ2 : |δ2| ≤ 67 / 33 * e) :
    |δ2 * x ^ 3 - β * (x ^ 2 + x * s + s ^ 2)| ≤ e ^ 2 * (67 / 32 * x ^ 2 + 3.2903 * b) := by
  have hb0 : 0 ≤ b := by linarith
  have t1 : |δ2 * x ^ 3| ≤ 67 / 32 * (e ^ 2 * x ^ 2) := by
    rw [show δ2 * x ^ 3 = (δ2 * x) * x ^ 2 by ring, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
    have h1 := mul_le_mul hδ2 hx (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg x)]
  have hx2 : x ^ 2 ≤ (33 / 32 * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hs2 : s ^ 2 ≤ (33 / 32 * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs.trans (by linarith)) 2
  have hq : |x ^ 2 + x * s + s ^ 2| ≤ 3 * (33 / 32 * e) ^ 2 := by
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (x + s)])]
    nlinarith [sq_nonneg (x - s)]
  have t2 : |β * (x ^ 2 + x * s + s ^ 2)| ≤ 3.2903 * (e ^ 2 * b) := by
    rw [abs_mul, abs_of_nonneg hβ0]
    have := mul_le_mul hβ1 hq (abs_nonneg _) (by positivity)
    nlinarith [mul_nonneg (sq_nonneg e) hb0]
  have := (abs_sub _ _).trans (add_le_add t1 t2)
  linarith

/-- the `(1+x)log(1+x)` remainder of `Φ_d` -/
theorem d3_D_rem {e x D2 : ℝ} (he : e ≤ 1 / 33) (hx : |x| ≤ 33 / 32 * e)
    (hD : |D2| ≤ (34 / 33) ^ 2) :
    |D2 * CChannel.pm1F x| ≤ 0.09712 * (e ^ 2 * x ^ 2) := by
  obtain ⟨hF0, hF1⟩ := CChannel.pm1F_bounds (by linarith : 33 / 32 * e < 1) hx
  have hx2 : x ^ 2 ≤ (33 / 32 * e) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h12 : 0 < 12 * (1 - 33 / 32 * e) := by linarith
  have hF2 : CChannel.pm1F x ≤ 0.09149 * (e ^ 2 * x ^ 2) := by
    refine hF1.trans ?_
    rw [div_le_iff₀ h12]
    have h4 : x ^ 4 ≤ (33 / 32 * e) ^ 2 * x ^ 2 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
    have := mul_nonneg (sq_nonneg e) (sq_nonneg x)
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 / 33 - e)]
  rw [abs_mul, abs_of_nonneg hF0]
  have := mul_le_mul hD hF2 hF0 (by positivity)
  nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg x)]

theorem d3_D_x2 {e s β b : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 33) (hs : |s| ≤ e) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 33 / 32 * b) (hβe : β ≤ 33 / 32 * e ^ 2) :
    (s - β) ^ 2 ≤ s ^ 2 + 65 / 1024 * b := by
  have hb0 : 0 ≤ b := by linarith
  have h1 : -s * β ≤ |s| * β := mul_le_mul_of_nonneg_right (neg_le_abs s) hβ0
  have h2 : |s| * β ≤ e * (33 / 32 * b) := mul_le_mul hs hβ1 hβ0 he0
  have h3 : β ^ 2 ≤ 33 / 32 * b * (33 / 32 * e ^ 2) := by
    rw [sq]; exact mul_le_mul hβ1 hβe hβ0 (by positivity)
  have h4 : e * b ≤ 1 / 33 * b := mul_le_mul_of_nonneg_right he hb0
  have h5 : e ^ 2 * b ≤ 1 / 1089 * b := by
    refine mul_le_mul_of_nonneg_right ?_ hb0
    nlinarith
  nlinarith

/-- `Φ_d`, pointwise: `Δ₂ φ(x₂)` with `x₂ = s − b + Q − R` (`Q = b†C′b`, `R` the pivot remainder) -/
theorem d3_ptD {e u w s a b Q R : ℝ} (he : e ≤ 1 / 33) (hu : |u| ≤ e) (hw : |w| ≤ e) (hs : |s| ≤ e)
    (ha : 0 ≤ a) (hua : u ^ 2 + a ≤ e ^ 2) (hwa : w ^ 2 + a ≤ e ^ 2) (hb0 : 0 ≤ b) (hbe : b ≤ e ^ 2)
    (hQ : |Q| ≤ e * b) (hR0 : 0 ≤ R) (hR1 : R ≤ e ^ 2 / (1 - e) * b) :
    |((1 + u) * (1 + w) - a) * ((1 + (s - b + Q - R)) * Real.log (1 + (s - b + Q - R)))
        - ((1 + u) * (1 + w) - a) * (s - b + Q - R)
        - ((s ^ 2 - 2 * (s * b) + (s ^ 2 * u + s ^ 2 * w)) / 2 - s ^ 3 / 6)|
      ≤ e ^ 2 * (4.27 * b + 0.95 * s ^ 2) := by
  have he0 : 0 ≤ e := (abs_nonneg u).trans hu
  obtain ⟨he2, -, -⟩ := d3_epow he0 he
  obtain ⟨hδ, -⟩ := d3_delta ha hua hwa
  -- the pivot correction `β = b − Q + R`
  have hR2 : R ≤ 33 / 32 * e ^ 2 * b := by
    refine hR1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg e) hb0, mul_nonneg (mul_nonneg (sq_nonneg e) hb0) he0]
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have heb : e ^ 2 * b ≤ 1 / 33 * (e * b) := by nlinarith [mul_nonneg he0 hb0]
  have heb' : e * b ≤ 1 / 33 * b := by nlinarith
  set β := b - Q + R with hβdef
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β ≤ 33 / 32 * b := by linarith
  have hβe : β ≤ 33 / 32 * e ^ 2 := by linarith
  have hβb : |β - b| ≤ 33 / 32 * e * b := by rw [abs_le]; constructor <;> linarith
  have hxβ : s - b + Q - R = s - β := by rw [hβdef]; ring
  rw [hxβ]
  set x := s - β with hxdef
  have hx : |x| ≤ 33 / 32 * e := by
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    rw [abs_le]; constructor <;> linarith
  -- `Δ₂ = 1 + δ₂`
  set δ := u * w - a with hδdef
  set δ2 := u + w + δ with hδ2def
  have hδ2 : |δ2| ≤ 67 / 33 * e := by
    refine (abs_add_le _ _).trans ?_
    have := (abs_add_le u w).trans (add_le_add hu hw)
    linarith
  have hD2 : (1 + u) * (1 + w) - a = 1 + δ2 := by rw [hδ2def, hδdef]; ring
  rw [hD2]
  have hD2b : |1 + δ2| ≤ (34 / 33) ^ 2 := by
    refine (abs_add_le _ _).trans ?_; rw [abs_one]; nlinarith
  have hF : (1 + x) * Real.log (1 + x) = x + x ^ 2 / 2 - x ^ 3 / 6 + CChannel.pm1F x := by
    rw [CChannel.pm1F]; ring
  rw [hF]
  have hid : (1 + δ2) * (x + x ^ 2 / 2 - x ^ 3 / 6 + CChannel.pm1F x) - (1 + δ2) * x
        - ((s ^ 2 - 2 * (s * b) + (s ^ 2 * u + s ^ 2 * w)) / 2 - s ^ 3 / 6)
      = (-2 * s * (β - b) + β ^ 2 + δ * s ^ 2 - 2 * δ2 * s * β + δ2 * β ^ 2) / 2
        - (δ2 * x ^ 3 - β * (x ^ 2 + x * s + s ^ 2)) / 6 + (1 + δ2) * CChannel.pm1F x := by
    rw [hxdef, hδ2def]; ring
  rw [hid]
  have t1 := d3_D_rho he0 he hs hβ0 hβ1 hβe hβb hδ hδ2
  have t2 := d3_D_cub he0 hs hβ0 hβ1 hx hδ2
  have t3 := d3_D_rem he hx hD2b
  have hx2 : e ^ 2 * x ^ 2 ≤ e ^ 2 * (s ^ 2 + 65 / 1024 * b) :=
    mul_le_mul_of_nonneg_left (d3_D_x2 he0 he hs hβ0 hβ1 hβe) (sq_nonneg e)
  have hsum : |(-2 * s * (β - b) + β ^ 2 + δ * s ^ 2 - 2 * δ2 * s * β + δ2 * β ^ 2) / 2
        - (δ2 * x ^ 3 - β * (x ^ 2 + x * s + s ^ 2)) / 6 + (1 + δ2) * CChannel.pm1F x|
      ≤ e ^ 2 * (7.379 * b + s ^ 2) / 2 + e ^ 2 * (67 / 32 * x ^ 2 + 3.2903 * b) / 6
        + 0.09712 * (e ^ 2 * x ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) t3)
    · rw [abs_div, abs_two]; linarith
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  refine hsum.trans ?_
  have := mul_nonneg (sq_nonneg e) hb0
  have := mul_nonneg (sq_nonneg e) (sq_nonneg s)
  linarith

end Rate2
