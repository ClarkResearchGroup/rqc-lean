import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Real Finset BigOperators

namespace EntropyIdentity

/-- `∑ i, (λ i / T) log (λ i / T) = (∑ λ log λ)/T − log T` for `T = ∑ λ > 0`. -/
lemma sum_div_mul_log_div {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    (hT : 0 < ∑ j, lam j) :
    ∑ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = (∑ i, lam i * log (lam i)) / (∑ j, lam j) - log (∑ j, lam j) := by
  have h1 : ∀ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = (lam i * log (lam i)) / (∑ j, lam j) - log (∑ j, lam j) * (lam i / (∑ j, lam j)) := by
    intro i
    rw [log_div (hlam i).ne' hT.ne']
    ring
  calc ∑ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = ∑ i, ((lam i * log (lam i)) / (∑ j, lam j)
          - log (∑ j, lam j) * (lam i / (∑ j, lam j))) := sum_congr rfl (fun i _ => h1 i)
    _ = (∑ i, lam i * log (lam i)) / (∑ j, lam j)
          - log (∑ j, lam j) * ((∑ i, lam i) / (∑ j, lam j)) := by
        rw [sum_sub_distrib, sum_div, sum_div, mul_sum]
    _ = (∑ i, lam i * log (lam i)) / (∑ j, lam j) - log (∑ j, lam j) := by
        rw [div_self hT.ne', mul_one]

/-- (eq:Sexact) `S = log d + log Z − D̂/Z` with `Z = tr X/d`, `D̂ = tr(X log X)/d`, for the eigenvalues `λ` of `X ≻ 0`. -/
theorem entropy_identity {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i) :
    -∑ i, (lam i / (∑ j, lam j)) * log (lam i / (∑ j, lam j))
      = log d + log ((∑ i, lam i) / d) - ((∑ i, lam i * log (lam i)) / d) / ((∑ i, lam i) / d) := by
  have hT : 0 < ∑ j, lam j :=
    Finset.sum_pos (fun i _ => hlam i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hT0 : (∑ j, lam j) ≠ 0 := hT.ne'
  have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
  rw [sum_div_mul_log_div lam hlam hT, log_div hT0 hd0]
  field_simp
  ring

/-- (eq:decomp0) the `K = 0` decomposition: `log Z − D̂/Z = −D̂ + [log Z − D̂ (1/Z − 1)]`, for `Z ≠ 0` (pure algebra). -/
theorem decomp0 (Z D : ℝ) (hZ : Z ≠ 0) :
    log Z - D / Z = -D + (log Z - D * (1 / Z - 1)) := by
  ring

/-- pointwise `|λ log λ| ≤ e⁻¹` on `(0,1]` and `|λ log λ| ≤ λ²` on `[1,∞)`, hence `|λ log λ| ≤ λ² + e⁻¹` for all `λ > 0` -/
theorem abs_mul_log_le (x : ℝ) (hx : 0 < x) : |x * log x| ≤ x ^ 2 + exp (-1) := by
  have he : 0 < exp (-1) := exp_pos _
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  rcases le_or_gt x 1 with hle | hgt
  · -- `x ≤ 1`: `x log x ≤ 0` and `x log x ≥ −e⁻¹`
    have hlog : log x ≤ 0 := log_nonpos hx.le hle
    have hneg : x * log x ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨hx.le, hlog⟩)
    -- `1 − 1/(e x) ≤ log (e x) = 1 + log x`
    have hu : 0 < exp 1 * x := by positivity
    have h1 := one_sub_inv_le_log_of_pos hu
    rw [log_mul (exp_pos 1).ne' hx.ne', log_exp] at h1
    have h2 : -(exp 1 * x)⁻¹ ≤ log x := by linarith
    have h3 : x * (-(exp 1 * x)⁻¹) = -exp (-1) := by
      rw [exp_neg]
      field_simp
    have h4 : -exp (-1) ≤ x * log x := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h2 hx.le
    rw [abs_le]
    constructor <;> linarith
  · -- `x ≥ 1`: `0 ≤ log x ≤ x − 1`, so `0 ≤ x log x ≤ x² − x ≤ x²`
    have hlog0 : 0 ≤ log x := log_nonneg hgt.le
    have hlog1 : log x ≤ x - 1 := log_le_sub_one_of_pos hx
    have hpos : 0 ≤ x * log x := mul_nonneg hx.le hlog0
    have hup : x * log x ≤ x * (x - 1) := mul_le_mul_of_nonneg_left hlog1 hx.le
    rw [abs_le]
    constructor <;> nlinarith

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
#print axioms EntropyIdentity.abs_mul_log_le
#print axioms EntropyIdentity.abs_D_le
