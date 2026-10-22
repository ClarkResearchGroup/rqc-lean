import RqcLean.Matrix.Pivot
import ExactEntropy.Tools.PivotPerturbation
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv -- W4a: keeps the import closure of the old chain
import Mathlib.Analysis.Calculus.Deriv.Slope -- W4a: keeps the import closure of the old chain
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# Deterministic algebra of the pivot of `U diag(1 + c) U†`

Lemma `schur` of `exact_entropy_pivot.tex`. With `Ct := U diag(c) U†` (`|c_i| ≤ ε < 1`), `C' := Ct_[k]` (top-left
`k × k` block) and `b` the part of column `k` of `Ct` above the diagonal:

* `pivA_quad_norm_le`, `pivA_topLeft_quad_norm_le`: `|x† Ct x| ≤ ε |x|²` and the same for the compression `C'`;
* `pivA_colAbove_normSq_le`: `|b|² ≤ ε²`;
* `pivA_pivot_identity`: `π_k(1 + Ct) − 1 = Ct_kk − |b|² + b† C' b − R`, `R := b† C'² (1 + C')⁻¹ b`;
* `pivA_R_bounds`: `0 ≤ R ≤ ε²/(1−ε) |b|²`;
* `pivA_schurPivot_mem`: `1 − 2ε ≤ π_k(1 + Ct) ≤ 1 + 2ε` for `ε ≤ 1/4`;
* `pivA_continuous_schurPivot` and `pivA_integrable_schurPivot`: continuity and integrability of `π_k` against Haar measure.

All squared norms are written `∑ i, ‖x i‖ ^ 2`; quadratic forms `star x ⬝ᵥ A *ᵥ x`.
-/

open Rqc (colAbove colAbove_eq_mulVec_single continuous_schurPivot_cj sum_norm_sq_extendByZero sum_norm_sq_unitary_mulVec sum_norm_sq_nonneg sum_norm_sq_unitary_star_mulVec sum_norm_sq_single star_single_one sum_castLE_le topLeft_mulVec topLeft_one_add topLeft_quad extendByZero schurPivot topLeft)
open PivotPerturbation (remainder_bounds det_one_add_ne_zero schurPivot_one_add_sub_one)
open Matrix MeasureTheory

namespace CChannel

noncomputable section

set_option linter.unusedSectionVars false

/-- `Ct = U diag(c) U†` -/
abbrev pivCt {d : ℕ} (U : Rqc.UG d) (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Rqc.cj U (diagonal fun i => (c i : ℂ))

/-! ## The matrix `Ct = U diag(c) U†` -/

section Ct

variable {d : ℕ} (U : Rqc.UG d) (c : Fin d → ℝ)

lemma pivA_Ct_mulVec (x : Fin d → ℂ) :
    pivCt U c *ᵥ x = (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      (fun i => (c i : ℂ) * (star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i) := by
  simp only [pivCt, Rqc.cj, ← mulVec_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal]

/-- `x† Ct x = Σ c_i |(U† x)_i|²` -/
lemma pivA_quad_eq (x : Fin d → ℂ) :
    star x ⬝ᵥ pivCt U c *ᵥ x =
      ((∑ i, c i * ‖(star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [pivA_Ct_mulVec, dotProduct_mulVec]
  have : star x ᵥ* (U : Matrix (Fin d) (Fin d) ℂ) = star (star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) := by
    rw [star_mulVec, star_eq_conjTranspose (U : Matrix (Fin d) (Fin d) ℂ), conjTranspose_conjTranspose]
  rw [this]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul']

theorem pivA_Ct_isHermitian : Matrix.IsHermitian (pivCt U c) := by
  have hD : Matrix.IsHermitian (diagonal fun i => (c i : ℂ)) :=
    isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  have := isHermitian_mul_mul_conjTranspose (U : Matrix (Fin d) (Fin d) ℂ) hD
  rwa [← star_eq_conjTranspose] at this

theorem pivA_topLeft_isHermitian (k : ℕ) (hk : k ≤ d) :
    Matrix.IsHermitian (topLeft k hk (pivCt U c)) :=
  (pivA_Ct_isHermitian U c).submatrix (Fin.castLE hk)

variable {ε : ℝ}

/-- `|Re x† Ct x| ≤ ε |x|²` -/
theorem pivA_quad_re_le (hε : ∀ i, |c i| ≤ ε) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ pivCt U c *ᵥ x).re| ≤ ε * ∑ i, ‖x i‖ ^ 2 := by
  rw [pivA_quad_eq, Complex.ofReal_re, ← sum_norm_sq_unitary_star_mulVec U x, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, abs_norm]
  exact mul_le_mul_of_nonneg_right (hε i) (sq_nonneg _)

/-- `|x† Ct x| ≤ ε |x|²` (the form is real) -/
theorem pivA_quad_norm_le (hε : ∀ i, |c i| ≤ ε) (x : Fin d → ℂ) :
    ‖star x ⬝ᵥ pivCt U c *ᵥ x‖ ≤ ε * ∑ i, ‖x i‖ ^ 2 := by
  have h := pivA_quad_re_le U c hε x
  rw [pivA_quad_eq, Complex.ofReal_re] at h
  rw [pivA_quad_eq, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-- `|Ct x|² ≤ ε² |x|²` -/
theorem pivA_mulVec_normSq_le (hε : ∀ i, |c i| ≤ ε) (x : Fin d → ℂ) :
    ∑ i, ‖(pivCt U c *ᵥ x) i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  rw [pivA_Ct_mulVec, sum_norm_sq_unitary_mulVec, ← sum_norm_sq_unitary_star_mulVec U x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hε i) 2) (sq_nonneg _)

/-- compression: `|Re u† C' u| ≤ ε |u|²` -/
theorem pivA_topLeft_quad_re_le (k : ℕ) (hk : k ≤ d) (hε : ∀ i, |c i| ≤ ε) (u : Fin k → ℂ) :
    |(star u ⬝ᵥ topLeft k hk (pivCt U c) *ᵥ u).re| ≤ ε * ∑ i, ‖u i‖ ^ 2 := by
  rw [topLeft_quad, ← sum_norm_sq_extendByZero k hk u]
  exact pivA_quad_re_le U c hε _

/-- compression: `|u† C' u| ≤ ε |u|²` -/
theorem pivA_topLeft_quad_norm_le (k : ℕ) (hk : k ≤ d) (hε : ∀ i, |c i| ≤ ε) (u : Fin k → ℂ) :
    ‖star u ⬝ᵥ topLeft k hk (pivCt U c) *ᵥ u‖ ≤ ε * ∑ i, ‖u i‖ ^ 2 := by
  rw [topLeft_quad, ← sum_norm_sq_extendByZero k hk u]
  exact pivA_quad_norm_le U c hε _

/-- compression: `|C' u|² ≤ ε² |u|²` -/
theorem pivA_topLeft_mulVec_normSq_le (k : ℕ) (hk : k ≤ d) (hε : ∀ i, |c i| ≤ ε) (u : Fin k → ℂ) :
    ∑ i, ‖(topLeft k hk (pivCt U c) *ᵥ u) i‖ ^ 2 ≤ ε ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
  simp only [topLeft_mulVec]
  refine (sum_castLE_le k hk (fun j => ‖(pivCt U c *ᵥ extendByZero k hk u) j‖ ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [← sum_norm_sq_extendByZero k hk u]
  exact pivA_mulVec_normSq_le U c hε _

/-- `|b|² ≤ ε²` -/
theorem pivA_colAbove_normSq_le (hε : ∀ i, |c i| ≤ ε) (k : ℕ) (hk : k < d) :
    ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 ≤ ε ^ 2 := by
  simp only [colAbove_eq_mulVec_single]
  refine (sum_castLE_le k hk.le (fun j => ‖(pivCt U c *ᵥ Pi.single ⟨k, hk⟩ 1) j‖ ^ 2)
    (fun _ => sq_nonneg _)).trans ?_
  refine (pivA_mulVec_normSq_le U c hε _).trans (le_of_eq ?_)
  rw [sum_norm_sq_single, mul_one]

/-- `|Re Ct_jj| ≤ ε` -/
theorem pivA_diag_re_le (hε : ∀ i, |c i| ≤ ε) (j : Fin d) : |(pivCt U c j j).re| ≤ ε := by
  have h := pivA_quad_re_le U c hε (Pi.single j 1)
  rwa [star_single_one, single_one_dotProduct, mulVec_single_one, sum_norm_sq_single, mul_one] at h

/-- the `y`-form: `U diag(1 + c) U† = 1 + Ct` -/
theorem pivA_cj_one_add :
    Rqc.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ)) = 1 + pivCt U c := by
  have : (diagonal fun i => ((1 + c i : ℝ) : ℂ)) = 1 + diagonal fun i => (c i : ℂ) := by
    rw [← diagonal_one, diagonal_add]
    congr 1
    ext i
    simp
  rw [this, pivCt, Rqc.cj, Rqc.cj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mem_unitaryGroup_iff.mp U.2]

end Ct

/-! ## The pivot identity and bounds -/

section pivot

variable {d : ℕ}

variable (U : Rqc.UG d) (c : Fin d → ℝ) {ε : ℝ}

/-- `1 + C'` is invertible -/
theorem pivA_det_topLeft_ne_zero (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k ≤ d) :
    (1 + topLeft k hk (pivCt U c)).det ≠ 0 :=
  det_one_add_ne_zero _ hε1 (pivA_topLeft_quad_re_le U c k hk hε)

/-- **Lemma schur (ii)**: `π_k(1 + Ct) − 1 = Ct_kk − |b|² + b† C' b − R` -/
theorem pivA_pivot_identity (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    schurPivot k hk (1 + pivCt U c) - 1 =
      (pivCt U c ⟨k, hk⟩ ⟨k, hk⟩).re - ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2
        + (star (colAbove k hk (pivCt U c)) ⬝ᵥ topLeft k hk.le (pivCt U c) *ᵥ
            colAbove k hk (pivCt U c)).re
        - (star (colAbove k hk (pivCt U c)) ⬝ᵥ (topLeft k hk.le (pivCt U c) *
            topLeft k hk.le (pivCt U c) * (1 + topLeft k hk.le (pivCt U c))⁻¹) *ᵥ
            colAbove k hk (pivCt U c)).re :=
  schurPivot_one_add_sub_one k hk _ (pivA_det_topLeft_ne_zero U c hε hε1 k hk.le)

/-- **Lemma schur (iii)**: `0 ≤ R ≤ ε²/(1−ε) |b|²` -/
theorem pivA_R_bounds (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    0 ≤ (star (colAbove k hk (pivCt U c)) ⬝ᵥ (topLeft k hk.le (pivCt U c) *
            topLeft k hk.le (pivCt U c) * (1 + topLeft k hk.le (pivCt U c))⁻¹) *ᵥ
            colAbove k hk (pivCt U c)).re ∧
    (star (colAbove k hk (pivCt U c)) ⬝ᵥ (topLeft k hk.le (pivCt U c) *
            topLeft k hk.le (pivCt U c) * (1 + topLeft k hk.le (pivCt U c))⁻¹) *ᵥ
            colAbove k hk (pivCt U c)).re
      ≤ ε ^ 2 / (1 - ε) * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 := by
  obtain ⟨h0, h1⟩ := remainder_bounds _ (pivA_topLeft_isHermitian U c k hk.le) hε1
    (pivA_topLeft_quad_re_le U c k hk.le hε) (colAbove k hk (pivCt U c))
  refine ⟨h0, h1.trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (pivA_topLeft_mulVec_normSq_le U c k hk.le hε _)
    (by linarith)

/-- the pivot of `1 + Ct` lies in `[1 − 2ε, 1 + ε]` for `ε ≤ 1/4` -/
theorem pivA_schurPivot_mem' (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    1 - 2 * ε ≤ schurPivot k hk (1 + pivCt U c) ∧ schurPivot k hk (1 + pivCt U c) ≤ 1 + ε := by
  have hε1 : ε < 1 := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε ⟨k, hk⟩)
  have hid := pivA_pivot_identity U c hε hε1 k hk
  have ha := abs_le.1 (pivA_diag_re_le U c hε ⟨k, hk⟩)
  have hB := pivA_colAbove_normSq_le U c hε k hk
  have hB0 := sum_norm_sq_nonneg (colAbove k hk (pivCt U c))
  have hq := abs_le.1 (pivA_topLeft_quad_re_le U c k hk.le hε (colAbove k hk (pivCt U c)))
  obtain ⟨hR0, hR1⟩ := pivA_R_bounds U c hε hε1 k hk
  have hc : ε ^ 2 / (1 - ε) ≤ 1 / 12 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hR2 := hR1.trans (mul_le_mul_of_nonneg_right hc hB0)
  have hεB : ε * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 ≤
      1 / 4 * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 := mul_le_mul_of_nonneg_right hε4 hB0
  have hεB' : ε * ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 ≤
      ∑ i, ‖colAbove k hk (pivCt U c) i‖ ^ 2 := by linarith
  have hε2 : ε ^ 2 ≤ ε / 4 := by nlinarith
  constructor <;> linarith

/-- **the pivot interval**: `1 − 2ε ≤ π_k(1 + Ct) ≤ 1 + 2ε` for `ε ≤ 1/4` -/
theorem pivA_schurPivot_mem (hε : ∀ i, |c i| ≤ ε) (hε4 : ε ≤ 1 / 4) (k : ℕ) (hk : k < d) :
    1 - 2 * ε ≤ schurPivot k hk (1 + pivCt U c) ∧ schurPivot k hk (1 + pivCt U c) ≤ 1 + 2 * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε ⟨k, hk⟩)
  obtain ⟨h1, h2⟩ := pivA_schurPivot_mem' U c hε hε4 k hk
  exact ⟨h1, by linarith⟩

end pivot

/-! ## Continuity and integrability over `U(d)` -/

section integrability

variable {d : ℕ}

variable (c : Fin d → ℝ) {ε : ℝ}

/-- `U ↦ π_k(U diag(1 + c) U†)` is continuous on `U(d)` -/
theorem pivA_continuous_schurPivot (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    Continuous fun U : Rqc.UG d =>
      schurPivot k hk (Rqc.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ))) := by
  refine continuous_schurPivot_cj _ k hk fun U => ?_
  rw [pivA_cj_one_add, topLeft_one_add]
  exact pivA_det_topLeft_ne_zero U c hε hε1 k hk.le

theorem pivA_integrable_schurPivot (hε : ∀ i, |c i| ≤ ε) (hε1 : ε < 1) (k : ℕ) (hk : k < d) :
    Integrable (fun U : Rqc.UG d =>
      schurPivot k hk (Rqc.cj U (diagonal fun i => ((1 + c i : ℝ) : ℂ)))) Rqc.haarU :=
  Rqc.integrable_haarU_of_continuous _ (pivA_continuous_schurPivot c hε hε1 k hk)

end integrability

end

end CChannel

#print axioms CChannel.pivA_quad_norm_le
#print axioms CChannel.pivA_topLeft_quad_norm_le
#print axioms CChannel.pivA_colAbove_normSq_le
#print axioms CChannel.pivA_pivot_identity
#print axioms CChannel.pivA_R_bounds
#print axioms CChannel.pivA_schurPivot_mem
#print axioms CChannel.pivA_cj_one_add
#print axioms CChannel.pivA_continuous_schurPivot
