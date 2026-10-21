import RqcLean.Spectral.PowerSums

/-!
# The bound `κ ≤ 1.004 ε²` for `d ≥ 16`

Numerical sharpening of `Rqc.PowerSums.κ_le_two` used by the explicit constants of the entropy-walk theorems.
-/

namespace PowerSums

open Rqc.PowerSums

/-- `κ ≤ 1.004 ε²` for `d ≥ 16` -/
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

end PowerSums

#print axioms PowerSums.κ_le_eps
