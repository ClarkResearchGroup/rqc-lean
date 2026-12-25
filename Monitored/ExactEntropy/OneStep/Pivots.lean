import ExactEntropy.Setting
import ExactEntropy.OneStep.PivotAlgebra
import ExactEntropy.Walk.Moments
import RqcLean.Haar.Twirl3
import RqcLean.Matrix.Pivots.Cholesky
import RqcLean.Matrix.Pivots.SchurPivot
import RqcLean.Spectral.PowerSums

/-!
# Rate notes: the pivots `π_m(I + C̃)` of `V diag(y_A) V†`

The pivot functional `piv c m = π_m(I + U diag(c) U†)` (0-indexed `m`) and the facts about it shared by the
files `OneStep/Zeta3` and, in the library `EntropyRates`, `EntropyRates/Covariance/PivotMoments`, `EntropyRates/Coefficient/BulkLabels`,
`EntropyRates/Coefficient/Bulk`, `EntropyRates/Coefficient/Deriv3`, `EntropyRates/Coefficient/Deriv3Haar`:

* `continuous_piv`: `U ↦ π_m(I + C̃)` is continuous (`‖c‖∞ < 1`);
* `schurPivot_one`, `piv_one`: the second pivot `π₁(M) = Re(M₁₁ − conj(M₀₁) M₀₀⁻¹ M₀₁)` and
  `π₁(I + C̃) = 1 + w − |c|²/(1+u)`;
* `diag_stepEig`, `cj_stepEig`, `pivots_zero_stepEig`: `V diag(y_A) V† = I + C̃` and `π₀ = 1 + u`.
-/

open Matrix Rqc

noncomputable section

namespace OneStep

section pivots

variable {d : ℕ}

/-- the pivot `π_m(I + C̃)` of `I + U diag(c) U†` (0-indexed `m`) -/
abbrev piv (c : Fin d → ℝ) (m : ℕ) (hm : m < d) (U : UG d) : ℝ :=
  Rqc.schurPivot m hm (1 + OneStep.pivCt U c)

/-- `U ↦ π_m(I + C̃)` is continuous -/
theorem continuous_piv (c : Fin d → ℝ) (hε : Rqc.PowerSums.ε c < 1) (m : ℕ) (hm : m < d) :
    Continuous (piv c m hm) := by
  have := OneStep.pivA_continuous_schurPivot c (Rqc.PowerSums.abs_le_eps c) hε m hm
  simp only [OneStep.pivA_cj_one_add] at this
  exact this

/-- the second pivot explicitly: `π₁(M) = Re(M₁₁ − conj(M₀₁) M₀₀⁻¹ M₀₁)` -/
theorem schurPivot_one {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) :
    Rqc.schurPivot 1 (by omega) M = (M 1 1 - star (M 0 1) * (M 0 0)⁻¹ * M 0 1).re := by
  unfold Rqc.schurPivot
  have hinv : (Rqc.topLeft 1 (by omega) M)⁻¹ = (M 0 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one, Ring.inverse_eq_inv']
    rfl
  rw [hinv]
  simp [dotProduct, Rqc.colAbove, Matrix.smul_mulVec, mul_assoc]

/-- `π₂(I + C̃) = 1 + w − |c|²/(1+u)` (`x = w − |c|²/(1+u)`) -/
theorem piv_one {k : ℕ} (c : Fin (k + 2) → ℝ) (U : UG (k + 2)) :
    piv c 1 (by omega) U = 1 + (Rqc.Cubic.Ct c U 1 1).re
      - ‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) := by
  unfold piv
  rw [schurPivot_one]
  have h00 : (1 + OneStep.pivCt U c) 0 0 = (((1 + (Rqc.Cubic.Ct c U 0 0).re : ℝ)) : ℂ) := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Complex.ofReal_add, Complex.ofReal_one,
      Rqc.Cubic.Ct_diag_real]
  have h01 : (1 + OneStep.pivCt U c) 0 1 = Rqc.Cubic.Ct c U 0 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_ne (by simp), zero_add]
  have h11 : (1 + OneStep.pivCt U c) 1 1 = 1 + Rqc.Cubic.Ct c U 1 1 := by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
  rw [h00, h01, h11]
  have hs : star (Rqc.Cubic.Ct c U 0 1) * (((1 + (Rqc.Cubic.Ct c U 0 0).re : ℝ)) : ℂ)⁻¹
      * Rqc.Cubic.Ct c U 0 1
      = ((‖Rqc.Cubic.Ct c U 0 1‖ ^ 2 / (1 + (Rqc.Cubic.Ct c U 0 0).re) : ℝ) : ℂ) := by
    rw [mul_comm (star _) _, mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_div,
      Complex.ofReal_pow, div_eq_inv_mul]
  rw [hs, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]

variable (B : Matrix (Fin d) (Fin d) ℂ)

/-- `diag(y_A) = diag(1 + c)` -/
theorem diag_stepEig :
    (diagonal fun i => (Setting.stepEig B i : ℂ))
      = diagonal fun i => ((1 + Setting.stepC B i : ℝ) : ℂ) := by
  congr 1
  funext i
  simp [Setting.stepC]

/-- `V diag(y_A) V† = I + C̃` -/
theorem cj_stepEig (V : UG d) :
    cj V (diagonal fun i => (Setting.stepEig B i : ℂ)) = 1 + OneStep.pivCt V (Setting.stepC B) := by
  rw [diag_stepEig, OneStep.pivA_cj_one_add]

end pivots

/-- `π₀(I + C̃) = 1 + u` on the process -/
theorem pivots_zero_stepEig {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (V : UG (k + 1)) :
    Rqc.pivots (cj V (diagonal fun i => (Setting.stepEig B i : ℂ))) 0
      = 1 + (Rqc.Cubic.Ct (Setting.stepC B) V ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
  rw [cj_stepEig, show (0 : Fin (k + 1)) = ⟨0, Nat.succ_pos k⟩ from rfl, Rqc.pivots_zero_of_pos]
  simp [Rqc.Cubic.Ct, Rqc.Cubic.Dm, OneStep.pivCt]

end OneStep
