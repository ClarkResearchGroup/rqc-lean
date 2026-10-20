import RqcLean.Haar.Commutant
import RqcLean.Haar.Conj

/-!
# The degree-one Haar twirl

`twirl X = ∫ U X U† dU` (entrywise) equals `(tr X / d)·1`: left invariance (`twirl_conj_invariant`), the
trace is preserved (`trace_twirl`), and a matrix commuting with all unitaries is scalar
(`eq_smul_one_of_comm_unitary`).  Corollaries: `integral_trace_conj`
(`E tr(A U† X U) = tr A tr X / d`) and the matrix-unit forms `integral_conjV(_apply)` (`E U† P U`).
-/

open MeasureTheory Matrix Set

noncomputable section

namespace Rqc

variable {d : ℕ}

/-- the degree-one twirl `∫ U X U† dU`, defined entrywise -/
def twirl (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU

/-- invariance: `V (twirl X) V† = twirl X` for every unitary `V` -/
theorem twirl_conj_invariant (X : Matrix (Fin d) (Fin d) ℂ) (V : UG d) :
    (V : Matrix (Fin d) (Fin d) ℂ) * twirl X * star (V : Matrix (Fin d) (Fin d) ℂ) = twirl X := by
  ext i j
  -- left side: a finite double sum of constants times integrals; pull inside the integral
  have hint : ∀ a b, Integrable (fun U : UG d =>
      ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) a b) haarU :=
    fun a b => integrable_entry _ (continuous_conj X) a b
  calc ((V : Matrix (Fin d) (Fin d) ℂ) * twirl X * star (V : Matrix (Fin d) (Fin d) ℂ)) i j
      = ∑ b, (∑ a, (V : Matrix (Fin d) (Fin d) ℂ) i a *
          ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) a b ∂haarU)
          * star ((V : Matrix (Fin d) (Fin d) ℂ) j b) := by
        simp only [Matrix.mul_apply, twirl, Matrix.of_apply, Matrix.star_apply]
    _ = ∫ U : UG d, ∑ b, (∑ a, (V : Matrix (Fin d) (Fin d) ℂ) i a *
          ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) a b)
          * star ((V : Matrix (Fin d) (Fin d) ℂ) j b) ∂haarU := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, integral_finsetSum]
          · refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
            rw [integral_const_mul]
          · intro a _; exact (hint a b).const_mul _
        · intro b _
          exact (integrable_finsetSum _ fun a _ => (hint a b).const_mul _).mul_const _
    _ = ∫ U : UG d, (((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ) * X *
          star ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        have hmat : ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ) * X *
            star ((V * U : UG d) : Matrix (Fin d) (Fin d) ℂ)
            = (V : Matrix (Fin d) (Fin d) ℂ) * ((U : Matrix (Fin d) (Fin d) ℂ) * X *
              star (U : Matrix (Fin d) (Fin d) ℂ)) * star (V : Matrix (Fin d) (Fin d) ℂ) := by
          simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
        beta_reduce
        rw [hmat]
        simp only [Matrix.mul_apply, Matrix.star_apply]
    _ = twirl X i j := by
        rw [integral_mul_left_eq_self
          (fun U : UG d => ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) i j) V]
        rfl

/-- the trace of the twirl is the trace -/
theorem trace_twirl (X : Matrix (Fin d) (Fin d) ℂ) : (twirl X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, twirl, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun i _ => integrable_entry _ (continuous_conj X) i i)]
  have : ∀ U : UG d, ∑ i, ((U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)) i i
      = X.trace := by
    intro U
    have h := Matrix.trace_mul_cycle (U : Matrix (Fin d) (Fin d) ℂ) X (star (U : Matrix (Fin d) (Fin d) ℂ))
    simp only [Matrix.trace, Matrix.diag] at h ⊢
    rw [h]
    have hU : star (U : Matrix (Fin d) (Fin d) ℂ) * U = 1 := Unitary.coe_star_mul_self U
    rw [hU, Matrix.one_mul]
  simp only [this, integral_const, probReal_univ, one_smul, Matrix.trace, Matrix.diag]

theorem twirl_eq (X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    twirl X = (X.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← trace_twirl X]
  exact eq_smul_one_of_comm_unitary (twirl X) (twirl_conj_invariant X) hd

/-- `E_U tr(A U† X U) = tr A · tr X / d`: the martingale property of `Z = tr X / d`. -/
theorem integral_trace_conj (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = A.trace * X.trace / d := by
  -- tr(A U† X U) = tr((U A U†) X) = Σ_{i,j} (U A U†)_{ij} X_{ji}
  have hpt : ∀ U : UG d,
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) i j * X j i := by
    intro U
    rw [show A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
        = (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (A * star (U : Matrix (Fin d) (Fin d) ℂ) * X)
        = ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) * X by
          simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_entry _ (continuous_conj A) i j).mul_const _)]
  simp_rw [integral_finsetSum _ (fun j _ => (integrable_entry _ (continuous_conj A) _ j).mul_const _),
    integral_mul_const]
  have htw : ∀ i j, ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ) * A * star (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU
      = (A.trace / d) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    intro i j
    have := congrFun (congrFun (twirl_eq A hd) i) j
    simpa [twirl] using this
  simp_rw [htw]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag]
  ring

/-! ### Matrix-unit forms of `E U† P U` -/

/-- `E (U†PU)_{ij} = (tr P / d) δ_{ij}` -/
theorem integral_conjV_apply (P : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) (i j : Fin d) :
    ∫ U : UG d, (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU
      = (P.trace / d) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  have hE : ∀ M : Matrix (Fin d) (Fin d) ℂ, (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
    intro M
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have h := integral_trace_conj (Matrix.single j i (1 : ℂ)) P hd
  simp_rw [hE] at h
  rw [h]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.trace_single_eq_same]
  · simp [Matrix.trace_single_eq_of_ne j i (1 : ℂ) (Ne.symm hij), Matrix.one_apply_ne hij]

/-- `E U†PU = (tr P / d) · 1` (matrix of entrywise Haar integrals) -/
theorem integral_conjV (P : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    (Matrix.of fun i j => ∫ U : UG d,
        (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU)
      = (P.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact integral_conjV_apply P hd i j

end Rqc
