import RqcLean.Haar.Commutant
import RqcLean.Haar.Conj
import RqcLean.Haar.Index
import RqcLean.Haar.MatrixIntegral

/-!
# The degree-one Haar twirl

`twirl X = ∫ U X U† dU` (entrywise) equals `(tr X / d)·1`: this is the case `ι = Fin d` of the twirl for any finite
index type (`twirlι_eq` in `RqcLean.Haar.Index`; `twirl_eq_twirlι` is `rfl`).  The twirl is invariant under
conjugation (`twirl_conj_invariant`, a case of `integral_conj_invariant`), the trace is preserved (`trace_twirl`),
and a matrix commuting with all unitaries is scalar (`eq_smul_one_of_comm_unitary`).  Corollaries:
`integral_trace_conj` (`E tr(A U† X U) = tr A tr X / d`), its `U X U†` form `integral_trace_mul_cj`, and the
matrix-unit form `integral_conjV_apply` (`E (U† P U)_{ij}`).
-/

open MeasureTheory Matrix Set

noncomputable section

namespace Rqc

variable {d : ℕ}

/-- the degree-one twirl `∫ U X U† dU`, defined entrywise -/
def twirl (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ U : UG d, (cj U X) i j ∂haarU

/-- `twirl` is `twirlι` at the index type `Fin d` -/
theorem twirl_eq_twirlι (X : Matrix (Fin d) (Fin d) ℂ) : twirl X = twirlι (Fin d) X := rfl

/-- invariance: `V (twirl X) V† = twirl X` for every unitary `V` -/
theorem twirl_conj_invariant (X : Matrix (Fin d) (Fin d) ℂ) (V : UG d) :
    cj V (twirl X) = twirl X :=
  twirlι_conj_invariant X V

/-- the trace of the twirl is the trace -/
theorem trace_twirl (X : Matrix (Fin d) (Fin d) ℂ) : (twirl X).trace = X.trace :=
  trace_twirlι X

/-- `∫ U X U† dU = (tr X / d) • 1` (`twirlι_eq` at `ι = Fin d`; the hypothesis `0 < d` is not needed) -/
theorem twirl_eq (X : Matrix (Fin d) (Fin d) ℂ) (_hd : 0 < d) :
    twirl X = (X.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have := twirlι_eq (ι := Fin d) X
  rwa [Fintype.card_fin] at this

/-- `E_U tr(A U† X U) = tr A · tr X / d`: the martingale property of `Z = tr X / d`. -/
theorem integral_trace_conj (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    ∫ U : UG d, (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = A.trace * X.trace / d := by
  -- tr(A U† X U) = tr((U A U†) X) = Σ_{i,j} (U A U†)_{ij} X_{ji}
  have hpt : ∀ U : UG d,
      (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, cj U A i j * X j i := by
    intro U
    rw [show A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))
        = (A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (A * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X)
        = cj U A * X by
          simp only [cj, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_entry _ (continuous_cj A) i j).mul_const _)]
  simp_rw [integral_finsetSum _ (fun j _ => (integrable_entry _ (continuous_cj A) _ j).mul_const _),
    integral_mul_const]
  have htw : ∀ i j, ∫ U : UG d, (cj U A) i j ∂haarU
      = (A.trace / d) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    intro i j
    have := congrFun (congrFun (twirl_eq A hd) i) j
    simpa [twirl] using this
  simp_rw [htw]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag]
  ring

/-- the `U X U†` form of `integral_trace_conj`: `E_U tr(A · U X U†) = tr A · tr X / d`. -/
theorem integral_trace_mul_cj (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    ∫ U : UG d, (A * cj U X).trace ∂haarU = A.trace * X.trace / d := by
  rw [integral_cj_comp (fun M : Matrix (Fin d) (Fin d) ℂ => (A * M).trace) X]
  exact integral_trace_conj A X hd

/-! ### Matrix-unit form of `E U† P U` -/

/-- `E (U†PU)_{ij} = (tr P / d) δ_{ij}` -/
theorem integral_conjV_apply (P : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) (i j : Fin d) :
    ∫ U : UG d, ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ)) i j ∂haarU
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

end Rqc
