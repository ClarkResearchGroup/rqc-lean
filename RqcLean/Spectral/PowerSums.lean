import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power sums of a real vector and the scalar statistics of a perturbation

For `c : Fin d → ℝ` (typically the eigenvalues of a perturbation `C = A − 1`):

* `p c j = Σ_i c_i^j`, `ε c = ‖c‖` (sup norm), `κ d c = d p₂/(d²−1)`;
* the elementary bounds `|c_i| ≤ ε`, `0 ≤ ε`, `0 ≤ p₂ ≤ d ε²`, `|p₃| ≤ ε p₂`, `|p₄| ≤ ε² p₂`;
* `κ` bounds: `0 < κ` (`2 ≤ d`, `p₂ > 0`), `κ ≤ 2 ε²` (`2 ≤ d`), `κ ≤ 1.004 ε²` (`16 ≤ d`).

The short names `p`, `ε`, `κ` live in the nested namespace `Rqc.PowerSums` (flattened into `Rqc` they would
shadow Mathlib and Lean core names such as the root `p`); downstream files write `open Rqc.PowerSums` or qualify.
-/

namespace Rqc.PowerSums

/-! ## Power sums -/

/-- power sums `p_j(c) = Σ_i c_i^j` of the perturbation -/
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

/-- `κ ≤ 2 ε²` for `d ≥ 2` -/
theorem κ_le_two {d : ℕ} (hd : 2 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 2 * ε c ^ 2 := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp2le := p2_le c
  have hesq : (0 : ℝ) ≤ ε c ^ 2 := sq_nonneg _
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  unfold κ
  rw [div_le_iff₀ hd21]
  nlinarith [mul_le_mul_of_nonneg_left hp2le (by linarith : (0 : ℝ) ≤ (d : ℝ)),
    mul_nonneg hesq (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 2)]

/-- `κ ≤ 1.004 ε²` for `d ≥ 16` (copy of `MeanSimple.κ_le_eps`) -/
theorem κ_le_eps {d : ℕ} (hd : 16 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 1.004 * ε c ^ 2 := by
  have hd' : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp2le := p2_le c
  have hesq : (0 : ℝ) ≤ ε c ^ 2 := sq_nonneg _
  have hd256 : (256 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 16)]
  have hd21 : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hfactor : (0 : ℝ) ≤ 0.004 * (d : ℝ) ^ 2 - 1.004 := by linarith
  unfold κ
  rw [div_le_iff₀ hd21]
  nlinarith [mul_le_mul_of_nonneg_left hp2le (by linarith : (0 : ℝ) ≤ (d : ℝ)),
    mul_nonneg hesq hfactor]

end Rqc.PowerSums
