import ExactEntropy.Walk.Process
import RqcLean.Matrix.Cholesky
import RqcLean.Probability.Integrable
import RqcLean.Haar.Basic
import RqcLean.Probability.Path
import Mathlib.Analysis.Calculus.Deriv.Inv -- W4a: keeps the import closure of the old chain
import Mathlib.Analysis.Calculus.Deriv.Slope -- W4a: keeps the import closure of the old chain
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# Theorem mult via the Gram–Schmidt walk

`exact_entropy_brownian.tex`, Proposition `iid` (the Laplace-transform form): for the walk
`W_t = U_{t-1} B ⋯ U_0 B` of `Walk/Process.lean` and real exponents `s`,

  `E_U [ E_V ∏ᵢ πᵢ(V X_t V†)^{sᵢ} ] = (E_V ∏ᵢ πᵢ(V B†B V†)^{sᵢ})^t`   (`mult`).

The ingredients (pivots as leading-minor ratios, multiplicativity of pivots along upper-triangular conjugation, QR
decomposition, right- and inversion-invariance of `haarU`, and the peeling step `pivotTransform_peel`:
`E_u T(N u B) = T(N) T(B)` for `T(G) := pivotTransform s (G†G)`) are in `RqcLean.Matrix.Cholesky`
and `RqcLean.Haar.Basic`; here `mult` is the induction over `t` (`Rqc.integral_pi_cons`: Fubini over
`Fin (t+1) → U(d)`, peeling the first coordinate).
-/

open Rqc
open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Walk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-! ## Theorem mult -/

theorem gs_X_eq (t : ℕ) (U : Fin t → Rqc.UG d) : X B t U = (W B t U)ᴴ * W B t U := rfl

/-- **Theorem mult** via the Gram–Schmidt walk:
`E_U pivotTransform s (X_t) = pivotTransform s (B†B)^t` for all real exponent vectors `s`. -/
theorem mult (hB : IsUnit B.det) (s : Fin d → ℝ) (t : ℕ) :
    ∫ U, pivotTransform s (X B t U) ∂(P t) = pivotTransform s (Bᴴ * B) ^ t := by
  induction t with
  | zero =>
    simp only [X_zero, pow_zero, pivotTransform_one, integral_const, smul_eq_mul, mul_one]
    simp
  | succ t ih =>
    have hFc : Continuous fun U : Fin (t + 1) → Rqc.UG d => pivotTransform s (X B (t + 1) U) :=
      continuous_pivotTransform_gram s (continuous_W B (t + 1)) (isUnit_det_W B hB (t + 1))
    have hpeel : ∀ V : Fin t → Rqc.UG d,
        ∫ u, pivotTransform s (X B (t + 1) (Fin.cons u V)) ∂Rqc.haarU
          = pivotTransform s (X B t V) * pivotTransform s (Bᴴ * B) := fun V => by
      have h := pivotTransform_peel B hB s (W B t V) (isUnit_det_W B hB t V)
      simp only [X, W_cons]
      exact h
    unfold P at ih ⊢
    rw [Rqc.integral_pi_cons Rqc.haarU t (Rqc.integrable_of_continuous _ hFc)]
    simp_rw [hpeel]
    rw [integral_mul_const, ih, pow_succ]

end Walk

#print axioms Walk.mult
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X
