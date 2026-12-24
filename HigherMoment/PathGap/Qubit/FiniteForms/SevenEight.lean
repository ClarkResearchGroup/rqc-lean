import PathGap.Qubit.FiniteForms.MidChains
import PathGap.Qubit.JointCriterion

/-!
# The brickwork norm for qubits on 7 and 8 sites

The joint forms of `MidChains.lean` are the hypotheses of the criteria `opSystem_haarBound_seven` and
`opSystem_haarBound_eight`.

## Main results

* `jointForm_seven_plus`, `jointForm_seven_minus`, `jointForm_eight_plus`: the joint forms in terms of `plusBound` and
  `minusBound`;
* **`brickworkBound_two_seven`**, **`brickworkBound_two_eight`**: `‖E_even E_odd − G‖ ≤ (4 / 5) cos (π / n)` for qubits,
  `n = 7, 8` and every `t`.
-/

open Rqc

noncomputable section

namespace PathGap.Qubit

theorem jointForm_seven_plus :
    JointForm 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) (5 / 8 * plusBound 7) (minusBound 7) := by
  rw [plusBound_seven, minusBound_seven]
  exact jointForm_seven_left_cos

theorem jointForm_seven_minus :
    JointForm 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) (plusBound 7) (3 / 8 * minusBound 7) := by
  rw [plusBound_seven, minusBound_seven]
  exact jointForm_seven_right_cos

theorem jointForm_eight_plus :
    JointForm 8 (4 / 5 * Real.cos (Real.pi / (8 : ℕ))) (plusBound 8) (plusBound 8) := by
  rw [plusBound_eight]
  exact jointForm_eight_cos

/-- **The upper bound for 7 sites.** -/
theorem brickworkBound_two_seven (t : ℕ) : BrickworkBound 2 t 7 (4 / 5 * Real.cos (Real.pi / (7 : ℕ))) :=
  (brickworkBound_iff_haarBound (by norm_num) (le_trans (by norm_num) le_four_fifths_cos_pi_div_seven)).2
    (opSystem_haarBound_seven t jointForm_seven_plus jointForm_seven_minus)

/-- **The upper bound for 8 sites.** -/
theorem brickworkBound_two_eight (t : ℕ) : BrickworkBound 2 t 8 (4 / 5 * Real.cos (Real.pi / (8 : ℕ))) :=
  (brickworkBound_iff_haarBound (by norm_num) (le_trans (by norm_num) le_four_fifths_cos_pi_div_eight)).2
    (opSystem_haarBound_eight t jointForm_eight_plus)

end PathGap.Qubit

end
