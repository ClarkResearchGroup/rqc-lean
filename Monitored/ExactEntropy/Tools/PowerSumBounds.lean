import RqcLean.Spectral.PowerSums

/-!
# The bound `κ ≤ 1.004 ε²` for `d ≥ 16`

Numerical sharpening of `Rqc.PowerSums.κ_le_two` used by the explicit constants of the entropy-walk theorems: a case
of the core estimate `Rqc.PowerSums.κ_le_mul` (`κ ≤ C ε²` for every `C ≥ d²/(d²−1)`), since `256/255 < 1.004`.
-/

namespace PowerSums

open Rqc.PowerSums

/-- `κ ≤ 1.004 ε²` for `d ≥ 16` -/
theorem κ_le_eps {d : ℕ} (hd : 16 ≤ d) (c : Fin d → ℝ) : κ d c ≤ 1.004 * ε c ^ 2 := by
  have hd' : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd256 : (256 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  refine κ_le_mul (by omega) c ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

end PowerSums
