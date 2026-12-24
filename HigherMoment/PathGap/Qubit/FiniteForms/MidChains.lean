import PathGap.Qubit.CliffordBound
import PathGap.Qubit.Criterion
import PathGap.Qubit.FiniteForms.OneLayerData
import PathGap.Qubit.FiniteForms.TwoLayerData

/-!
# The brickwork norm for qubits on 9 to 15 sites, and the joint forms for 7 and 8 sites

The certificates of `OneLayerData.lean` and `TwoLayerData.lean` contain rational lower bounds of `(4 / 5) cos (π / n)`
or of its square. This file proves these bounds and applies the criterion `haarBound_of_layerForm`.

## Main results

* `layerForm_mid`: `LayerForm n ((4 / 5) cos (π / n))` for `9 ≤ n ≤ 15`;
* **`brickworkBound_two_mid`**: `‖E_even E_odd − G‖ ≤ (4 / 5) cos (π / n)` for qubits, `9 ≤ n ≤ 15` and every `t`;
* `jointForm_seven_left_cos`, `jointForm_seven_right_cos`, `jointForm_eight_cos`: the joint forms for 7 and 8 sites with
  `c = (4 / 5) cos (π / n)`.
-/

open Rqc

noncomputable section

namespace PathGap.Qubit

/-! ## Lower bounds of the cosine -/

/-- The bound `1 - x ^ 2 / 2 ≤ cos x` at `x = π / m`, with a rational upper bound of `π`. -/
theorem one_sub_le_cos_pi_div {m : ℝ} (hm : 0 < m) : 1 - (3.1416 / m) ^ 2 / 2 ≤ Real.cos (Real.pi / m) := by
  have h1 : Real.pi / m ≤ 3.1416 / m := div_le_div_of_nonneg_right Real.pi_lt_d4.le hm.le
  have h2 := pow_le_pow_left₀ (div_nonneg Real.pi_pos.le hm.le) h1 2
  linarith only [h2, Real.one_sub_sq_div_two_le_cos (x := Real.pi / m)]

theorem le_sq_four_fifths_cos {m γ : ℝ} (hm : 0 < m) (h0 : 0 ≤ 1 - (3.1416 / m) ^ 2 / 2)
    (h : γ ≤ (4 / 5 * (1 - (3.1416 / m) ^ 2 / 2)) ^ 2) : γ ≤ (4 / 5 * Real.cos (Real.pi / m)) ^ 2 :=
  h.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) h0)
    (mul_le_mul_of_nonneg_left (one_sub_le_cos_pi_div hm) (by norm_num)) 2)

/-- The bound for 9 sites follows from `4 y ^ 3 - 3 y = 1 / 2` for `y = cos (π / 9)`. -/
theorem le_cos_pi_div_nine : 0.93967 ≤ Real.cos (Real.pi / 9) := by
  have h1 := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at h1
  have h2 : 0.9 ≤ Real.cos (Real.pi / 9) := le_trans (by norm_num) (one_sub_le_cos_pi_div (m := 9) (by norm_num))
  generalize Real.cos (Real.pi / 9) = y at *
  by_contra h
  have h3 : 0 < 0.93967 - y := sub_pos.2 (not_le.1 h)
  have h4 : 0 < 4 * (0.93967 ^ 2 + 0.93967 * y + y ^ 2) - 3 := by nlinarith only [h2]
  nlinarith only [mul_pos h3 h4, h1]

/-- The bound for 7 sites follows from `cos x = 2 cos (x / 2) ^ 2 - 1`. -/
theorem le_four_fifths_cos_pi_div_seven : 1801 / 2500 ≤ 4 / 5 * Real.cos (Real.pi / 7) := by
  have h1 := one_sub_le_cos_pi_div (m := 14) (by norm_num)
  have h2 := Real.cos_two_mul (Real.pi / 14)
  rw [show 2 * (Real.pi / 14) = Real.pi / 7 by ring] at h2
  have h3 := pow_le_pow_left₀ (by norm_num) h1 2
  rw [h2]
  norm_num at h3 ⊢
  linarith only [h3]

theorem le_four_fifths_cos_pi_div_eight : 369 / 500 ≤ 4 / 5 * Real.cos (Real.pi / 8) := by
  have h1 := one_sub_le_cos_pi_div (m := 8) (by norm_num)
  norm_num at h1 ⊢
  linarith only [h1]

/-! ## 9 to 15 sites -/

/-- The form of one layer for `9 ≤ n ≤ 15` and `c = (4 / 5) cos (π / n)`. -/
theorem layerForm_mid {n : ℕ} (h9 : 9 ≤ n) (h15 : n ≤ 15) : LayerForm n (4 / 5 * Real.cos (Real.pi / n)) := by
  have hL := labelGap (n := n) (by omega)
  interval_cases n
  · refine layerForm_nine hL ?_
    have h := pow_le_pow_left₀ (by norm_num) (mul_le_mul_of_nonneg_left le_cos_pi_div_nine
      (by norm_num : (0 : ℝ) ≤ 4 / 5)) 2
    exact le_trans (by norm_num) h
  · exact layerForm_ten hL (le_sq_four_fifths_cos (by norm_num) (by norm_num) (by norm_num))
  · exact layerForm_eleven hL (le_sq_four_fifths_cos (by norm_num) (by norm_num) (by norm_num))
  · exact layerForm_twelve hL (le_sq_four_fifths_cos (by norm_num) (by norm_num) (by norm_num))
  · exact layerForm_thirteen hL (le_sq_four_fifths_cos (by norm_num) (by norm_num) (by norm_num))
  · exact layerForm_fourteen hL (le_sq_four_fifths_cos (by norm_num) (by norm_num) (by norm_num))
  · exact layerForm_fifteen hL (le_sq_four_fifths_cos (by norm_num) (by norm_num) (by norm_num))

/-- **The upper bound for 9 to 15 sites.** For qubits `‖E_even E_odd − G‖ ≤ (4 / 5) cos (π / n)` at every order `t`. -/
theorem brickworkBound_two_mid {n : ℕ} (h9 : 9 ≤ n) (h15 : n ≤ 15) (t : ℕ) :
    BrickworkBound 2 t n (4 / 5 * Real.cos (Real.pi / n)) := by
  have hn : (9 : ℝ) ≤ n := by exact_mod_cast h9
  have hc : 0 ≤ 4 / 5 * Real.cos (Real.pi / n) := by
    refine mul_nonneg (by norm_num) (le_trans ?_ (one_sub_le_cos_pi_div (by linarith)))
    have h1 : (3.1416 : ℝ) / n ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  exact (brickworkBound_iff_haarBound (by omega) hc).2
    (haarBound_of_layerForm (opSystem n t) (by omega) hc (opSystem_cliffordBound (by omega) t) (labelGap (by omega))
      (layerForm_mid h9 h15))

/-! ## 7 and 8 sites -/

/-- The joint form for 7 sites and the first pair, `R = (5 / 8) L / m₊` and `S = L / (κ m₋)` with `d = 2 ^ 7`,
`N = d ^ 2 - 1`, `L = 7 d / (N (d - 8))`, `κ = (d + 8) / (d - 8)`, `m₊ = (d + 1) (d - 2) / 2`,
`m₋ = (d - 1) (d + 2) / 2`. -/
theorem jointForm_seven_left_cos :
    JointForm 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) (5 / 8 * (16 / 285309945)) (112 / 2299108305) :=
  jointForm_seven_left le_four_fifths_cos_pi_div_seven

/-- The joint form for 7 sites and the second pair, `R = L / m₊` and `S = (3 / 8) L / (κ m₋)`. -/
theorem jointForm_seven_right_cos :
    JointForm 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) (16 / 285309945) (3 / 8 * (112 / 2299108305)) :=
  jointForm_seven_right le_four_fifths_cos_pi_div_seven

/-- The joint form for 8 sites with `R = S = L / m₊`. -/
theorem jointForm_eight_cos :
    JointForm 8 (4 / 5 * Real.cos (Real.pi / (8 : ℕ))) (224 / 66308902815) (224 / 66308902815) :=
  jointForm_eight (labelGap (by norm_num)) le_four_fifths_cos_pi_div_eight

end PathGap.Qubit

end
