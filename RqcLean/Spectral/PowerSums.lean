import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power sums of a real vector and the second-moment constant `κ`

For `c : Fin d → ℝ` (for example the eigenvalues of a Hermitian matrix, or of a perturbation `A − 1` of the identity):

* `p c j = Σ_i c_i^j`, `ε c = ‖c‖` (sup norm), `κ d c = d p₂/(d²−1)` (the constant of the Haar second moment
  `E |(U diag(c) U†)_{ij}|² = p₂/(d²−1)` for `i ≠ j` when `Σ c = 0`);
* the elementary bounds `|c_i| ≤ ε`, `0 ≤ ε`, `0 ≤ p₂ ≤ d ε²`, `|p₃| ≤ ε p₂`, `|p₄| ≤ ε² p₂`;
* `κ` bounds: `0 < κ` (`2 ≤ d`, `p₂ > 0`), `0 ≤ κ` (`2 ≤ d`), and from the one estimate `κ ≤ d²/(d²−1) ε²`
  (`κ_le_sq_div`; `κ_le_mul` for any constant `C ≥ d²/(d²−1)`) the corollaries `κ ≤ (4/3) ε²` (`κ_le_four_thirds`)
  and `κ ≤ 2 ε²` (`κ_le_two`), both for `2 ≤ d`.

The short names `p`, `ε`, `κ` live in the nested namespace `Rqc.PowerSums` (flattened into `Rqc` they would
shadow Mathlib and Lean core names such as the root `p`); downstream files write `open Rqc.PowerSums` or qualify.
-/

namespace Rqc.PowerSums

/-! ## Power sums -/

/-- power sums `p_j(c) = Σ_i c_i^j` -/
noncomputable def p {d : ℕ} (c : Fin d → ℝ) (j : ℕ) : ℝ := ∑ i, c i ^ j

/-- `ε = ‖C‖ = max_i |c_i|` (sup norm on `Fin d → ℝ`) -/
noncomputable def ε {d : ℕ} (c : Fin d → ℝ) : ℝ := ‖c‖

/-- `κ = d p₂/(d²−1)` -/
noncomputable def κ (d : ℕ) (c : Fin d → ℝ) : ℝ := d * p c 2 / ((d : ℝ) ^ 2 - 1)

theorem abs_le_eps {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : |c i| ≤ ε c := by
  have := norm_le_pi_norm c i
  simpa [ε, Real.norm_eq_abs] using this

theorem p2_nonneg {d : ℕ} (c : Fin d → ℝ) : 0 ≤ p c 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem p2_le {d : ℕ} (c : Fin d → ℝ) : p c 2 ≤ d * ε c ^ 2 := by
  unfold p
  calc ∑ i, c i ^ 2 ≤ ∑ _i : Fin d, ε c ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_eps c i) 2
    _ = d * ε c ^ 2 := by simp

theorem abs_p3_le {d : ℕ} (c : Fin d → ℝ) : |p c 3| ≤ ε c * p c 2 := by
  unfold p
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_pow, pow_succ, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le_eps c i) (sq_nonneg _)

theorem abs_p4_le {d : ℕ} (c : Fin d → ℝ) : |p c 4| ≤ ε c ^ 2 * p c 2 := by
  unfold p
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h2 : |c i| ^ 2 ≤ ε c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_le_eps c i) 2
  have e : |c i ^ 4| = |c i| ^ 2 * c i ^ 2 := by rw [abs_pow, ← sq_abs (c i)]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

theorem eps_nonneg {d : ℕ} (c : Fin d → ℝ) : 0 ≤ ε c := norm_nonneg c

theorem κ_pos {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) (hp2 : 0 < p c 2) : 0 < κ d c := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold κ
  apply div_pos (mul_pos (by linarith) hp2)
  nlinarith

/-- `0 ≤ κ` for `d ≥ 2`. -/
theorem κ_nonneg {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) : 0 ≤ κ d c := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold κ
  exact div_nonneg (mul_nonneg (by linarith) (p2_nonneg c)) (by nlinarith)

/-- **`κ ≤ d²/(d²−1) · ε²`** for `d ≥ 2`: the sharp form of the bounds on `κ` (it is `p₂ ≤ d ε²` divided by `d²−1`). -/
theorem κ_le_sq_div {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) :
    κ d c ≤ (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) * ε c ^ 2 := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  unfold κ
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left (p2_le c) (by linarith : (0 : ℝ) ≤ (d : ℝ))]) hd21.le

/-- `κ ≤ C ε²` for every constant `C ≥ d²/(d²−1)` (`d ≥ 2`). -/
theorem κ_le_mul {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) {C : ℝ}
    (hC : (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1) ≤ C) : κ d c ≤ C * ε c ^ 2 :=
  (κ_le_sq_div hd c).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

/-- `κ ≤ (4/3) ε²` for `d ≥ 2` -/
theorem κ_le_four_thirds {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 4 / 3 * ε c ^ 2 := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  refine κ_le_mul hd c ?_
  rw [div_le_iff₀ hd21]
  nlinarith

/-- `κ ≤ 2 ε²` for `d ≥ 2` -/
theorem κ_le_two {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 2 * ε c ^ 2 :=
  (κ_le_four_thirds hd c).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Rqc.PowerSums
