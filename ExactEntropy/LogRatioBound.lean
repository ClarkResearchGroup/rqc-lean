import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Log-ratio bound on the small-trace event (input to Lemma logZ (iii))

For eigenvalues `y i > 0`, `i : Fin d`, `d ≥ 2`, with `Σ y i < d/2` and the determinant
floor `Σ log y i ≥ −d Λ₀`, we show `|Σ y_i log y_i| ≤ L · Σ y_i` where
`L = d Λ₀ + (d−1) log(d/2)`.  The proof bounds every `|log y_i|` by `L` and applies the
triangle inequality.
-/

open Real Finset BigOperators

namespace LogRatioBound

/-- **Target.** `|Σ y_i log y_i| ≤ (d Λ₀ + (d−1) log(d/2)) · Σ y_i` when `Σ y_i < d/2` and
`Σ log y_i ≥ −d Λ₀`. -/
theorem logratio_bound {d : ℕ} (hd : 2 ≤ d) (y : Fin d → ℝ) (hy : ∀ i, 0 < y i)
    (Λ0 : ℝ) (hΛ0 : 0 ≤ Λ0) (hdet : -((d : ℝ) * Λ0) ≤ ∑ i, log (y i)) (hZ : ∑ i, y i < d / 2) :
    |∑ i, y i * log (y i)| ≤ ((d : ℝ) * Λ0 + ((d : ℝ) - 1) * log (d / 2)) * ∑ i, y i := by
  set L : ℝ := (d : ℝ) * Λ0 + ((d : ℝ) - 1) * log (d / 2) with hL
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ log ((d : ℝ) / 2) := log_nonneg (by linarith)
  have hdΛ : 0 ≤ (d : ℝ) * Λ0 := by positivity
  -- each eigenvalue is at most the whole sum
  have hle : ∀ i, y i ≤ ∑ j, y j := fun i =>
    single_le_sum (fun j _ => (hy j).le) (mem_univ i)
  -- upper bound on each log
  have hup : ∀ i, log (y i) < log ((d : ℝ) / 2) := fun i =>
    log_lt_log (hy i) (lt_of_le_of_lt (hle i) hZ)
  -- lower bound on each log from the determinant floor
  have hlow : ∀ i, -L ≤ log (y i) := by
    intro i
    have hsplit : ∑ j, log (y j) = log (y i) + ∑ j ∈ univ.erase i, log (y j) :=
      (add_sum_erase univ _ (mem_univ i)).symm
    have hcard : ((#(univ.erase i) : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_fin, Nat.cast_sub (by omega)]
      simp
    have hrest : ∑ j ∈ univ.erase i, log (y j) ≤ ((d : ℝ) - 1) * log ((d : ℝ) / 2) := by
      calc ∑ j ∈ univ.erase i, log (y j)
          ≤ ∑ j ∈ univ.erase i, log ((d : ℝ) / 2) := sum_le_sum (fun j _ => (hup j).le)
        _ = (#(univ.erase i) : ℕ) • log ((d : ℝ) / 2) := by rw [sum_const]
        _ = ((d : ℝ) - 1) * log ((d : ℝ) / 2) := by rw [nsmul_eq_mul, hcard]
    linarith
  -- `|log y_i| ≤ L`
  have habs : ∀ i, |log (y i)| ≤ L := by
    intro i
    rw [abs_le]
    refine ⟨hlow i, ?_⟩
    have h1 := hup i
    have h2 : 0 ≤ ((d : ℝ) - 2) * log ((d : ℝ) / 2) :=
      mul_nonneg (by linarith) hlogd
    linarith
  calc |∑ i, y i * log (y i)|
      ≤ ∑ i, |y i * log (y i)| := abs_sum_le_sum_abs _ _
    _ = ∑ i, y i * |log (y i)| := by
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_pos (hy i)]
    _ ≤ ∑ i, y i * L := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (habs i) (hy i).le
    _ = L * ∑ i, y i := by rw [← sum_mul, mul_comm]

end LogRatioBound

#print axioms LogRatioBound.logratio_bound
