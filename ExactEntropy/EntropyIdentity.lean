import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RqcLean.Analysis.Entropy

open Real Finset BigOperators
open Rqc

namespace EntropyIdentity

/-- (eq:Sexact) `S = log d + log Z − D̂/Z` with `Z = tr X/d`, `D̂ = tr(X log X)/d`, for the eigenvalues `λ` of `X ≻ 0`. -/
theorem entropy_identity {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) :
    -∑ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = log d + log ((∑ i, lam i) / d) - ((∑ i, lam i * log (lam i)) / d) / ((∑ i, lam i) / d) := by
  have hT : 0 < ∑ j, lam j :=
    Finset.sum_pos (fun i _ => hlam i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hT0 : (∑ j, lam j) ≠ 0 := hT.ne'
  have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
  rw [sum_div_mul_log_div lam (fun i => (hlam i).le) hT, log_div hT0 hd0]
  field_simp
  ring

/-- (eq:decomp0) the `K = 0` decomposition: `log Z − D̂/Z = −D̂ + [log Z − D̂ (1/Z − 1)]`, for `Z ≠ 0` (pure algebra). -/
theorem decomp0 (Z D : ℝ) (hZ : Z ≠ 0) :
    log Z - D / Z = -D + (log Z - D * (1 / Z - 1)) := by
  ring

/-- `|D̂| ≤ m̂₂ + e⁻¹` -/
theorem abs_D_le {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) :
    |(∑ i, lam i * log (lam i)) / d| ≤ (∑ i, lam i ^ 2) / d + exp (-1) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
  rw [abs_div, Nat.abs_cast]
  calc |∑ i, lam i * log (lam i)| / d
      ≤ (∑ i, |lam i * log (lam i)|) / d :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hd'.le
    _ ≤ (∑ i, (lam i ^ 2 + exp (-1))) / d :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun i _ => abs_mul_log_le (lam i) (hlam i))) hd'.le
    _ = (∑ i, lam i ^ 2) / d + exp (-1) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
          mul_div_cancel_left₀ _ hd0]

end EntropyIdentity

#print axioms EntropyIdentity.entropy_identity
#print axioms EntropyIdentity.decomp0
#print axioms EntropyIdentity.abs_D_le
