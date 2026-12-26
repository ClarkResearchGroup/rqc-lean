import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountUpperArith
import Designs.Graphs.GraphPacking
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.CountDefs
import Designs.Model.MinCutDefsStatement
import Designs.Constants.PairDefect
import Designs.Constants.PolynomialBounds

/-!
# Arithmetic of the matched reduction for random edges

Real-number inequalities for the proofs of the matched theorems for random edges
(`Designs/Strong/Additive/HigherMoments/RandomEdges/PolynomialInK/Design.lean`). No operators appear in this file.
Throughout, `x = log (1/θ)` and `U = log n + x`.

## Main results

* `maReps θ η`: number of repetitions that amplify a parallel error `θ ≤ 1/4` to `η` (`maReps_spec`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-! ## Logarithms -/

/-- `log_q (e^y) ≤ 2 y` for `q ≥ 2`, `y ≥ 0`. -/
theorem ma_div_log_q (hq : 2 ≤ q) {y : ℝ} (hy : 0 ≤ y) : y / Real.log q ≤ 2 * y := by
  have h := half_le_log_q hq
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ## Seed accuracy -/

theorem ma_rpow_eq_exp (hn : 2 ≤ n) (hθ : 0 < θ) (C : ℝ) :
    (θ / n) ^ C = Real.exp (-(C * (Real.log n + Real.log (1 / θ)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div hθ.ne' hn0.ne', one_div, Real.log_inv]
  congr 1
  ring

/-! ## Logarithms of the accuracy -/

theorem ma_log_136_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) : Real.log 136 ≤ 4 * Real.log (1 / θ) := by
  have h : Real.log 136 ≤ Real.log (4 ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  have := ma_log_four_le hθ hθ4
  push_cast at h
  linarith

/-! ## The middle count -/

theorem ma_div_rcSigma_le {E c : ℕ} (hc1 : 1 ≤ c) : (E : ℝ) / rcSigma c ≤ 2 * ((E : ℝ) / c) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hs := rcSigma_pos c
  have hs2 : (c : ℝ) / 2 ≤ rcSigma c := le_max_right _ _
  calc (E : ℝ) / rcSigma c ≤ (E : ℝ) / ((c : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hs2
    _ = 2 * ((E : ℝ) / c) := by field_simp

/-! ## Repetitions -/

/-- Repetitions that amplify a parallel error `θ` to `η`: `⌈2 log (1/η) / log (1/θ)⌉₊`. -/
def maReps (θ η : ℝ) : ℕ := ⌈2 * Real.log (1 / η) / Real.log (1 / θ)⌉₊

/-- `m ≥ maReps θ η` blocks of error `θ ≤ 1/4` have error `(2θ)^m / 2 ≤ η`. -/
theorem maReps_spec {η : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hη : 0 < η) {m : ℕ} (hm : maReps θ η ≤ m) :
    (2 * θ) ^ m / 2 ≤ η := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h1 : 2 * Real.log (1 / η) / Real.log (1 / θ) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hl] at h1
  have h2 : 2 * θ ≤ Real.exp (-(Real.log (1 / θ) / 2)) := by
    refine (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
    have h3 := ma_log_four_le hθ hθ4
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [Real.log_mul (by norm_num) hθ.ne']
    rw [one_div, Real.log_inv] at h3 ⊢
    linarith
  have h5 : (2 * θ) ^ m ≤ η := by
    calc (2 * θ) ^ m ≤ Real.exp (-(Real.log (1 / θ) / 2)) ^ m := pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp (m * -(Real.log (1 / θ) / 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log η) := by
          refine Real.exp_le_exp.mpr ?_
          rw [one_div η, Real.log_inv] at h1
          linarith
      _ = η := Real.exp_log hη
  have : 0 ≤ (2 * θ) ^ m := by positivity
  linarith

theorem one_le_maReps {η : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hη : 0 < η) (hη1 : η < 1) : 1 ≤ maReps θ η := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  exact Nat.ceil_pos.mpr (by positivity)

theorem maReps_le {η b : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hb : 0 ≤ b) (h : Real.log (1 / η) ≤ b) :
    (maReps θ η : ℝ) ≤ 2 * b / Real.log (1 / θ) + 1 := by
  have hl : 0 < Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  exact ma_ceil_le (div_le_div_of_nonneg_right (by linarith) hl.le) (by positivity)

end StrongKDesign

end
