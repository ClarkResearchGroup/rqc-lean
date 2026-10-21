import ExactEntropy.Walk.Process
import RqcLean.Matrix.Cholesky
import RqcLean.Probability.Integrable
import RqcLean.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv -- W4a: keeps the import closure of the old chain
import Mathlib.Analysis.Calculus.Deriv.Slope -- W4a: keeps the import closure of the old chain
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# Theorem mult via the Gram–Schmidt walk

`exact_entropy_brownian.tex`, Proposition `iid` (the Laplace-transform form): for the walk
`W_t = U_{t-1} B ⋯ U_0 B` of `Walk/Process.lean` and real exponents `s`,

  `E_U [ E_V ∏ᵢ πᵢ(V X_t V†)^{sᵢ} ] = (E_V ∏ᵢ πᵢ(V B†B V†)^{sᵢ})^t`   (`mult`).

The ingredients (pivots as leading-minor ratios, multiplicativity of pivots along upper-triangular conjugation, QR
decomposition, right- and inversion-invariance of `haarU`, and the peeling step `gs_peel`:
`E_u T(N u B) = T(N) T(B)` for `T(G) := pivotTransform s (G†G)`) are in `RqcLean.Matrix.Cholesky`
and `RqcLean.Haar.Basic`; here `mult` is the induction over `t` (Fubini over `Fin (t+1) → U(d)`).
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
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => Rqc.UG d) 0
    have hmp : MeasurePreserving e (P (t + 1)) (Rqc.haarU.prod (P t)) :=
      measurePreserving_piFinSuccAbove (fun _ => Rqc.haarU) 0
    let F : Rqc.UG d × (Fin t → Rqc.UG d) → ℝ := fun p =>
      pivotTransform s ((W B t p.2 * ((p.1 : Matrix (Fin d) (Fin d) ℂ) * B))ᴴ *
        (W B t p.2 * ((p.1 : Matrix (Fin d) (Fin d) ℂ) * B)))
    have hF : ∀ U, pivotTransform s (X B (t + 1) U) = F (e U) := by
      intro U
      have hU : U = e.symm (e U) := (e.symm_apply_apply U).symm
      conv_lhs => rw [hU]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, gs_X_eq]
      simp only [F, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.insertNth_zero', W_cons]
    have hFc : Continuous F := by
      refine gs_continuous_T s (((continuous_W B t).comp continuous_snd).matrix_mul
        ((Rqc.continuous_coe.comp continuous_fst).matrix_mul continuous_const)) fun p => ?_
      rw [Matrix.det_mul, Matrix.det_mul]
      exact (isUnit_det_W B hB t p.2).mul ((Rqc.isUnit_det_unitary p.1).mul hB)
    calc ∫ U, pivotTransform s (X B (t + 1) U) ∂P (t + 1) = ∫ U, F (e U) ∂P (t + 1) := by
          simp_rw [hF]
      _ = ∫ p, F p ∂(Rqc.haarU.prod (P t)) := hmp.integral_comp e.measurableEmbedding F
      _ = ∫ U', ∫ u, F (u, U') ∂Rqc.haarU ∂P t :=
          integral_prod_symm F (Rqc.integrable_of_continuous _ hFc)
      _ = ∫ U', pivotTransform s (X B t U') * pivotTransform s (Bᴴ * B) ∂P t := by
          congr 1
          funext U'
          exact gs_peel B hB s (W B t U') (isUnit_det_W B hB t U')
      _ = _ := by rw [integral_mul_const, ih, pow_succ]

end Walk

#print axioms Walk.mult
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X
