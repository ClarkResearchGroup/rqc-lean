import ExactEntropy.Walk.Moments
import RqcLean.Spectral.PowerSums
import RqcLean.Matrix.Pivots.Cholesky
import RqcLean.Spectral.Psi

/-!
# §0 Setting: the step matrix and its scalar statistics

The monitored process `Walk.X B t` is driven by a fixed invertible `B`. Its one-step matrix is
`A = Bᴴ B` (same spectrum as the paper's `B B†`), normalised by `tr A = d`. We write `y_A` for the
eigenvalues of `A`, `c = y_A − 1` for those of `C = A − I`, and use the scalar statistics of `OneStep.Defs`:
`ε = ‖c‖∞`, `p_j = Σ c_i^j`, `κ = d p₂/(d²−1)`.
-/

open Matrix

namespace Setting

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- the one-step matrix `A = Bᴴ B` -/
abbrev stepMat : Matrix (Fin d) (Fin d) ℂ := Bᴴ * B

theorem stepMat_isHermitian : (stepMat B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B

/-- eigenvalues `y_A` of the one-step matrix -/
noncomputable def stepEig : Fin d → ℝ := (stepMat_isHermitian B).eigenvalues

/-- eigenvalues `c = y_A − 1` of `C = A − I` -/
noncomputable def stepC : Fin d → ℝ := fun i => stepEig B i - 1

/-! ## Spectral facts about the step matrix -/

/-- `ψ_α(A) = ψ_α(diag y_A)`: the spectral theorem and unitary invariance (`Rqc.Spectral.psi_conj`) -/
theorem psi_stepMat (α : Fin d → ℝ) :
    Rqc.Spectral.psi α (stepMat B) = Rqc.Spectral.psi α (diagonal fun i => (stepEig B i : ℂ)) := by
  have h := (stepMat_isHermitian B).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  exact Rqc.Spectral.psi_conj α (stepMat_isHermitian B).eigenvectorUnitary _

/-- `tr A = Σ y_A` -/
theorem trace_stepMat : (stepMat B).trace.re = ∑ i, stepEig B i := by
  rw [(stepMat_isHermitian B).trace_eq_sum_eigenvalues, Complex.re_sum]
  rfl

/-- `y_A > 0` for invertible `B` -/
theorem stepEig_pos (hB : IsUnit B.det) (i : Fin d) : 0 < stepEig B i :=
  (Rqc.posDef_conjTranspose_mul_self_of_isUnit hB).eigenvalues_pos i

/-- `Σ c = 0` from the trace normalisation `tr A = d` -/
theorem sum_stepC (htr : (stepMat B).trace.re = d) : ∑ i, stepC B i = 0 := by
  unfold stepC
  rw [Finset.sum_sub_distrib, ← trace_stepMat, htr]
  simp

theorem stepC_def : stepC B = fun i => stepEig B i - 1 := rfl

end Setting
