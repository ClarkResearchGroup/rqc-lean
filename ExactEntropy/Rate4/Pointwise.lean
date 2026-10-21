import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rate note 4, §3: the pointwise cubic remainder (Lemma 3.3, l. 232–248)

`r₃(Z) = log Z − ζ + ζ²/2`, `ζ = Z − 1`.
* `r3_pointwise` (**Lemma 3.3**): `|r₃(Z) + ζ³ log Z| ≤ |ζ|³(1 + |log Z|)` for every `Z > 0`;
* `cubic_pointwise` (the pointwise step of Prop. 3.5, l. 282–284): with `Y = G − log Z` and
  `0 ≤ Y ≤ log m̂₂ − 2 log Z`, `|r₃ + ζ³(Y + log Z)| ≤ |ζ|³(1 + 3|log Z| + log(m̂₂ + e³))`
  (`log m̂₂ ≤ (log m̂₂)₊ ≤ log(m̂₂ + e³)`; Lean's `log 0 = 0` makes `m̂₂ = 0` harmless).
-/

open Real

namespace Rate4

/-! ### Scalar helpers (shared with `Rate2.Cubic`) -/

/-- `f 0 = 0`, `f′ ≥ 0` on `(0, ∞)` imply `f ≥ 0` on `[0, ∞)` -/
theorem pt_cub_nonneg_Ici {f f' : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 < x → 0 ≤ f' x) (h0 : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := f')
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    · intro y hy; rw [interior_Ici] at hy; exact (hf y (le_of_lt hy)).hasDerivWithinAt
    · intro y hy; rw [interior_Ici] at hy; exact h' y hy
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  linarith

/-- `f 0 = 0`, `f′ ≤ 0` on `(a, 0)` imply `f ≥ 0` on `[a, 0]` -/
theorem pt_cub_nonneg_Icc {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, a ≤ x → x ≤ 0 → HasDerivAt f (f' x) x) (h' : ∀ x, a < x → x < 0 → f' x ≤ 0)
    (h0 : f 0 = 0) {x : ℝ} (hx : a ≤ x) (hx0 : x ≤ 0) : 0 ≤ f x := by
  have ha : a ≤ 0 := hx.trans hx0
  have hm : AntitoneOn f (Set.Icc a 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a 0) (f' := f')
      (fun y hy => (hf y hy.1 hy.2).continuousAt.continuousWithinAt)
    · intro y hy; rw [interior_Icc] at hy; exact (hf y hy.1.le hy.2.le).hasDerivWithinAt
    · intro y hy; rw [interior_Icc] at hy; exact h' y hy.1 hy.2
  have := hm ⟨hx, hx0⟩ ⟨ha, le_refl 0⟩ hx0
  linarith

/-- `d/dx (log(1+x) − x + x²/2) = x²/(1+x)` -/
theorem pt_cub_hasDerivAt_r3 {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => Real.log (1 + y) - y + y ^ 2 / 2) (x ^ 2 / (1 + x)) x := by
  have hl : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
    have := ((hasDerivAt_id x).const_add 1).log hx.ne'
    simpa using this
  have := (hl.sub (hasDerivAt_id' x)).add ((hasDerivAt_pow 2 x).div_const 2)
  convert this using 1
  have h1 : (1 : ℝ) + x ≠ 0 := hx.ne'
  rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x by norm_num]
  field_simp
  ring

/-- `r₃(z) := log(1+z) - z + z²/2 ≤ 0` for `-1 < z ≤ 0` (instantiate `pt_cub_nonneg_Icc` at
`a = z` itself: the derivative hypotheses only need to hold on `(z, 0)`, where `1 + x > 0`). -/
private theorem pt_r3_nonpos {z : ℝ} (hz : -1 < z) (hz0 : z ≤ 0) :
    Real.log (1 + z) - z + z ^ 2 / 2 ≤ 0 := by
  have := pt_cub_nonneg_Icc (a := z) (f := fun y => -(Real.log (1 + y) - y + y ^ 2 / 2))
    (f' := fun x => -(x ^ 2 / (1 + x)))
    (fun x hx _ => (pt_cub_hasDerivAt_r3 (by linarith)).neg)
    (fun x hx _ => by
      have : 0 ≤ x ^ 2 / (1 + x) := div_nonneg (sq_nonneg x) (by linarith)
      linarith)
    (by simp) (le_refl z) hz0
  linarith

/-- `r₃(z) ≥ z³/(2(1+z))` for `-1 < z ≤ 0` (`h(ζ) = log(1+ζ) − ζ + ζ²/(2(1+ζ))` is antitone on
`(−1, 0]` with `h(0) = 0`; again instantiate at `a = z`). -/
private theorem pt_r3_ge {z : ℝ} (hz : -1 < z) (hz0 : z ≤ 0) :
    z ^ 3 / (2 * (1 + z)) ≤ Real.log (1 + z) - z + z ^ 2 / 2 := by
  have key := pt_cub_nonneg_Icc (a := z)
    (f := fun y => (Real.log (1 + y) - y + y ^ 2 / (2 * (1 + y))))
    (f' := fun x => -(x ^ 2 / (2 * (1 + x) ^ 2)))
    (fun x hx hx0 => ?_) (fun x hx hx0 => ?_) (by norm_num) (le_refl z) hz0
  · -- `h(z) ≥ 0`
    have h1 : (1 : ℝ) + z ≠ 0 := by linarith
    have heq : Real.log (1 + z) - z + z ^ 2 / (2 * (1 + z))
        = (Real.log (1 + z) - z + z ^ 2 / 2) - z ^ 3 / (2 * (1 + z)) := by
      field_simp; ring
    rw [heq] at key
    linarith
  · -- `HasDerivAt` of `h` at `x`
    have h1 : (1 : ℝ) + x ≠ 0 := by linarith
    have hl : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log h1
      simpa using this
    have hden : HasDerivAt (fun y : ℝ => 2 * (1 + y)) 2 x := by
      have := ((hasDerivAt_id x).const_add 1).const_mul (2 : ℝ)
      simpa using this
    have hquot := (hasDerivAt_pow 2 x).div hden (by positivity : (2 : ℝ) * (1 + x) ≠ 0)
    have hsum := (hl.sub (hasDerivAt_id' x)).add hquot
    convert hsum using 1
    field_simp
    ring
  · -- `f' x ≤ 0`
    have : 0 ≤ x ^ 2 / (2 * (1 + x) ^ 2) := by positivity
    linarith

/-- **Lemma 3.3** -/
theorem r3_pointwise (Z : ℝ) (hZ : 0 < Z) :
    |Real.log Z - (Z - 1) + (Z - 1) ^ 2 / 2 + (Z - 1) ^ 3 * Real.log Z|
      ≤ |Z - 1| ^ 3 * (1 + |Real.log Z|) := by
  set z := Z - 1 with hzdef
  have hZz : Z = 1 + z := by rw [hzdef]; ring
  have hzgt : -1 < z := by rw [hzdef]; linarith
  rw [hZz]
  set r3 := Real.log (1 + z) - z + z ^ 2 / 2 with hr3def
  show |r3 + z ^ 3 * Real.log (1 + z)| ≤ |z| ^ 3 * (1 + |Real.log (1 + z)|)
  rcases le_or_gt 0 z with hz0 | hz0
  · -- `z ≥ 0`, i.e. `Z ≥ 1`
    have hlog0 : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith)
    have hlo : 0 ≤ r3 := by
      refine pt_cub_nonneg_Ici (f := fun y => Real.log (1 + y) - y + y ^ 2 / 2)
        (f' := fun x => x ^ 2 / (1 + x)) (fun x hx => pt_cub_hasDerivAt_r3 (by linarith))
        (fun x hx => by positivity) (by simp) hz0
    have hhi : r3 ≤ z ^ 3 / 3 := by
      have := pt_cub_nonneg_Ici (f := fun y => y ^ 3 / 3 - (Real.log (1 + y) - y + y ^ 2 / 2))
        (f' := fun x => x ^ 2 - x ^ 2 / (1 + x)) (fun x hx => ?_) (fun x hx => ?_) (by simp) hz0
      · linarith
      · have := ((hasDerivAt_pow 3 x).div_const 3).sub (pt_cub_hasDerivAt_r3 (by linarith))
        convert this using 1
        push_cast; ring
      · have : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
        linarith
    have hz3 : 0 ≤ z ^ 3 := pow_nonneg hz0 3
    rw [abs_of_nonneg hz0, abs_of_nonneg hlog0]
    have hφ0 : 0 ≤ r3 + z ^ 3 * Real.log (1 + z) := by
      nlinarith [mul_nonneg hz3 hlog0]
    rw [abs_of_nonneg hφ0]
    nlinarith [mul_nonneg hz3 hlog0]
  · -- `z < 0`, i.e. `0 < Z < 1`
    have hlog0 : Real.log (1 + z) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hr3le : r3 ≤ 0 := pt_r3_nonpos hzgt hz0.le
    have hφeq : z ^ 3 * Real.log (1 + z) = (-z) ^ 3 * (-Real.log (1 + z)) := by ring
    -- the key bound `-r3 ≤ (-z)³(1 + 2(-log(1+z)))`, split as in the note
    have hkey : -r3 ≤ (-z) ^ 3 * (1 + 2 * (-Real.log (1 + z))) := by
      rcases le_or_gt (1 / 2) (1 + z) with hZhalf | hZhalf
      · -- `1/2 ≤ Z < 1`: `r3 ≥ z³/(2(1+z))` gives `-r3 ≤ (-z)³ ≤ (-z)³(1 + 2L)`
        have hge := pt_r3_ge hzgt hz0.le
        have h1z : 0 < 1 + z := by linarith
        have hc3 : 0 ≤ (-z) ^ 3 := pow_nonneg (by linarith) 3
        have hL0 : 0 ≤ -Real.log (1 + z) := by linarith
        have heq : z ^ 3 / (2 * (1 + z)) = -((-z) ^ 3 * (2 * (1 + z))⁻¹) := by
          rw [div_eq_mul_inv]; ring
        rw [heq] at hge
        have hinvle : (2 * (1 + z))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; linarith
        have h3 : (-z) ^ 3 * (2 * (1 + z))⁻¹ ≤ (-z) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hinvle hc3
        nlinarith [mul_nonneg hc3 hL0]
      · -- `0 < Z < 1/2`: use the log bound `-log Z ≤ c/(1-c)`, `c = -z`
        have hc1 : (1 : ℝ) / 2 < -z := by linarith
        have hcupper : -z < 1 := by linarith
        have hc3 : 0 ≤ (-z) ^ 3 := pow_nonneg (by linarith) 3
        have hZpos : 0 < 1 + z := by linarith
        have hcompl : 1 - -z = 1 + z := by ring
        have h1mc : 0 < 1 - -z := by rw [hcompl]; exact hZpos
        have hZinv : Real.log (1 + z)⁻¹ ≤ (1 + z)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hloginv : Real.log (1 + z)⁻¹ = -Real.log (1 + z) := Real.log_inv _
        have hZeq : (1 + z)⁻¹ - 1 = -z / (1 - -z) := by
          rw [hcompl]; field_simp; ring
        have hLbound : -Real.log (1 + z) ≤ -z / (1 - -z) := by
          rw [hloginv, hZeq] at hZinv; exact hZinv
        have hL0 : 0 ≤ -Real.log (1 + z) := by linarith
        have hr3eq : r3 = -(-Real.log (1 + z)) + -z + (-z) ^ 2 / 2 := by
          rw [hr3def]; ring
        rcases le_or_gt (1 / 2) ((-z) ^ 3) with hbig | hsmall
        · -- `2c³ ≥ 1`
          nlinarith [sq_nonneg (-z), hr3eq]
        · -- `2c³ < 1`
          have hpoly : (2 * (-z) - 1) * ((-z) + 1) ≥ 0 := by nlinarith
          have hpolydiv : -z / (1 - -z) * (1 - 2 * (-z) ^ 3) ≤ -z + (-z) ^ 2 / 2 + (-z) ^ 3 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ h1mc]
            nlinarith [hpoly]
          have h1sub : 0 < 1 - 2 * (-z) ^ 3 := by linarith
          have hLfinal : -Real.log (1 + z) * (1 - 2 * (-z) ^ 3)
              ≤ -z + (-z) ^ 2 / 2 + (-z) ^ 3 :=
            le_trans (mul_le_mul_of_nonneg_right hLbound h1sub.le) hpolydiv
          nlinarith [hLfinal, hr3eq]
    rw [abs_of_neg hz0, abs_of_nonpos hlog0]
    have hc3 : 0 ≤ (-z) ^ 3 := pow_nonneg (by linarith) 3
    have hL0 : 0 ≤ -Real.log (1 + z) := by linarith
    rw [abs_le]
    constructor
    · nlinarith [hkey, hφeq]
    · nlinarith [hr3le, hc3, hφeq]

/-- the pointwise bound of Prop. 3.5 (`Y = G − log Z = log d − S`) -/
theorem cubic_pointwise (Z m2 Y : ℝ) (hZ : 0 < Z) (hm2 : 0 ≤ m2) (hY0 : 0 ≤ Y)
    (hY : Y ≤ Real.log m2 - 2 * Real.log Z) :
    |Real.log Z - (Z - 1) + (Z - 1) ^ 2 / 2 + (Z - 1) ^ 3 * (Y + Real.log Z)|
      ≤ |Z - 1| ^ 3 * (1 + 3 * |Real.log Z| + Real.log (m2 + exp 3)) := by
  have hphi := r3_pointwise Z hZ
  have hsplit : Real.log Z - (Z - 1) + (Z - 1) ^ 2 / 2 + (Z - 1) ^ 3 * (Y + Real.log Z)
      = (Real.log Z - (Z - 1) + (Z - 1) ^ 2 / 2 + (Z - 1) ^ 3 * Real.log Z)
        + (Z - 1) ^ 3 * Y := by ring
  rw [hsplit]
  have hYcube : |(Z - 1) ^ 3 * Y| = |Z - 1| ^ 3 * Y := by
    rw [abs_mul, abs_of_nonneg hY0, abs_pow]
  have htri := abs_add_le (Real.log Z - (Z - 1) + (Z - 1) ^ 2 / 2 + (Z - 1) ^ 3 * Real.log Z)
    ((Z - 1) ^ 3 * Y)
  rw [hYcube] at htri
  have hstep1 : |Real.log Z - (Z - 1) + (Z - 1) ^ 2 / 2 + (Z - 1) ^ 3 * Real.log Z|
      + |Z - 1| ^ 3 * Y
      ≤ |Z - 1| ^ 3 * (1 + |Real.log Z|) + |Z - 1| ^ 3 * Y := by linarith
  have hlogm2 : Real.log m2 ≤ Real.log (m2 + exp 3) := by
    rcases eq_or_lt_of_le hm2 with hm20 | hm2pos
    · rw [← hm20]
      simp
    · exact Real.log_le_log hm2pos (by linarith [Real.exp_pos (3 : ℝ)])
  have hcoef : 1 + |Real.log Z| + Y ≤ 1 + 3 * |Real.log Z| + Real.log (m2 + exp 3) := by
    have h1 : |Real.log Z| - 2 * Real.log Z ≤ 3 * |Real.log Z| := by
      rcases abs_cases (Real.log Z) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    linarith [hY, hlogm2]
  have hcube0 : 0 ≤ |Z - 1| ^ 3 := by positivity
  have hstep2 : |Z - 1| ^ 3 * (1 + |Real.log Z|) + |Z - 1| ^ 3 * Y
      ≤ |Z - 1| ^ 3 * (1 + 3 * |Real.log Z| + Real.log (m2 + exp 3)) := by
    nlinarith [mul_le_mul_of_nonneg_left hcoef hcube0]
  linarith [htri, hstep1, hstep2]

end Rate4
