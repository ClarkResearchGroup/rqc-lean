import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Results.ConstantsInternal

/-!
# The constants of the entropy factorization along a path

`pfW` and `pfGamma = e^{33/32}` are defined in the Statement file `Results/ConstantsInternal.lean`. The
theorem that uses these constants is in `Designs/KCopies/Step3RegionsToAll/Bisection.lean`.

## Main definitions

* `pfKleaf = (32 k (8 w₀) ln q + 8)/Δ + 4`, `w₀ = pfW q k`: the constant on intervals of at most `32 w₀` sites.
* `pfCpath = pfKleaf · pfGamma`: the constant on a path of any length.

## Main results

* `pfGamma_le`: `pfGamma ≤ 2.81`; `pfKleaf_ge_four`: `4 ≤ pfKleaf`.
-/

noncomputable section

namespace StrongKDesign

/-- The leaf constant: Lemma 4.3 on intervals of at most `32 w₀` sites, `(32 k (8 w₀) ln q + 8)/Δ + 4`. -/
def pfKleaf (q k : ℕ) (Δ : ℝ) : ℝ := (32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8) / Δ + 4

/-- The path constant `C_path = K_leaf · Γ`. -/
def pfCpath (q k : ℕ) (Δ : ℝ) : ℝ := pfKleaf q k Δ * pfGamma

theorem pfGamma_le : pfGamma ≤ 2.81 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 32) (by norm_num) (by norm_num)
  unfold pfGamma
  rw [show (33 / 32 : ℝ) = 1 + 1 / 32 by norm_num, Real.exp_add]
  calc Real.exp 1 * Real.exp (1 / 32) ≤ 2.7182818286 * (1 / (1 - 1 / 32)) :=
        mul_le_mul h1.le h2.le (Real.exp_pos _).le (by norm_num)
    _ ≤ 2.81 := by norm_num

theorem pfKleaf_ge_four (hq : 1 ≤ q) {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) : 4 ≤ pfKleaf q k Δ := by
  unfold pfKleaf
  have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have : 0 ≤ (32 * (k : ℝ) * ((8 * pfW q k : ℕ) : ℝ) * Real.log q + 8) / Δ := by positivity
  linarith

end StrongKDesign

end
