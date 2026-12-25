import Mathlib
import RqcLean.Entropy.DPI
import RqcLean.Entropy.Pinching.BlockSum
import RqcLean.Entropy.Weighted.Hellinger
import RqcLean.Matrix.Functions.SquareRoot

/-!
# The Hellinger distance to a conditional expectation is at most the relative entropy

For a conditional expectation `E`, `tr (√x − √(E x))² ≤ D(x‖E x)`. For positive definite `x` this is `whell_one_le_drelU`;
here it is extended by continuity to every positive semidefinite `x`.

## Main results

* `continuousOn_msqrt_stateSet`: the square root is continuous on the set of states;
* `hell_le_Drel`: the bound for every state;
* `hell_le_Drel_of_posSemidef`: the bound for every positive semidefinite matrix.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem continuousOn_msqrt_stateSet : ContinuousOn (Rqc.msqrt (ι := ι)) (Rqc.stateSet ι) := by
  have h : ContinuousOn (CFC.sqrt : Matrix ι ι ℂ → Matrix ι ι ℂ) (Rqc.stateSet ι) :=
    CFC.continuousOn_sqrt.mono fun X hX => Matrix.nonneg_iff_posSemidef.2 hX.1
  exact h.congr fun X hX => Rqc.msqrt_eq_cfc_sqrt hX.1

/-- `tr (√x − √(Ex))² ≤ D(x‖Ex)` for every state `x`. -/
theorem hell_le_Drel {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : Rqc.IsCondExp E) {x : Matrix ι ι ℂ}
    (hx : x ∈ Rqc.stateSet ι) :
    ((Rqc.msqrt x - Rqc.msqrt (E x)) ^ 2).trace.re ≤ Rqc.Drel x (E x) := by
  have hEs : Set.MapsTo E (Rqc.stateSet ι) (Rqc.stateSet ι) := fun σ hσ =>
    ⟨hE.posSemidef σ hσ.1, by rw [hE.trace]; exact hσ.2⟩
  have hEc : Continuous E := LinearMap.continuous_of_finiteDimensional E
  have heq : ∀ σ ∈ Rqc.stateSet ι, Rqc.Drel σ (E σ) = Rqc.vnEntropy (E σ) - Rqc.vnEntropy σ := fun σ hσ =>
    hE.Drel_eq_vnEntropy_sub' hσ.1 hσ.2
  have hf : ContinuousOn (fun σ => ((Rqc.msqrt σ - Rqc.msqrt (E σ)) ^ 2).trace.re) (Rqc.stateSet ι) := by
    have h1 : ContinuousOn (fun σ => Rqc.msqrt σ - Rqc.msqrt (E σ)) (Rqc.stateSet ι) :=
      continuousOn_msqrt_stateSet.sub (continuousOn_msqrt_stateSet.comp hEc.continuousOn hEs)
    have h2 : Continuous fun Y : Matrix ι ι ℂ => (Y ^ 2).trace.re :=
      Complex.continuous_re.comp (continuous_id.pow 2).matrix_trace
    exact h2.comp_continuousOn h1
  have hg : ContinuousOn (fun σ => Rqc.vnEntropy (E σ) - Rqc.vnEntropy σ) (Rqc.stateSet ι) :=
    (Rqc.continuousOn_vnEntropy_stateSet.comp hEc.continuousOn hEs).sub Rqc.continuousOn_vnEntropy_stateSet
  rw [heq x hx]
  refine Rqc.le_of_le_on_posDef (f := fun σ => ((Rqc.msqrt σ - Rqc.msqrt (E σ)) ^ 2).trace.re) hx
    (hf x hx) (hg x hx) fun σ hσ hpd => ?_
  have h := Rqc.whell_one_le_drelU hpd (hE.posDef hpd)
  rw [Rqc.whell, Rqc.drelU, Matrix.one_mul, hE.trace, heq σ hσ] at h
  linarith

/-- `tr (√x − √(Ex))² ≤ D(x‖Ex)` for every positive semidefinite `x`. -/
theorem hell_le_Drel_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) {x : Matrix ι ι ℂ} (hx : x.PosSemidef) :
    ((Rqc.msqrt x - Rqc.msqrt (E x)) ^ 2).trace.re ≤ Rqc.Drel x (E x) := by
  have hnn : 0 ≤ x.trace.re := (Complex.le_def.mp hx.trace_nonneg).1
  rcases hnn.eq_or_lt with h0 | hpos
  · have him : x.trace.im = 0 := ((Complex.le_def.mp hx.trace_nonneg).2).symm
    have hx0 : x = 0 := hx.trace_eq_zero_iff.1 (Complex.ext (by rw [← h0]; rfl) (by rw [him]; rfl))
    subst hx0
    have hs0 : Rqc.msqrt (0 : Matrix ι ι ℂ) = 0 := msqrt_eq_of_sq PosSemidef.zero (Matrix.zero_mul _)
    simp [hs0, Rqc.Drel]
  · set w := x.trace.re with hw
    set y := (w⁻¹ : ℝ) • x with hy
    have hys : y ∈ Rqc.stateSet ι := by
      refine ⟨hx.smul (inv_nonneg.2 hpos.le), ?_⟩
      rw [hy, trace_smul, Complex.smul_re, smul_eq_mul, ← hw, inv_mul_cancel₀ hpos.ne']
    have e : x = w • y := by rw [hy, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hEy : E x = w • E y := by rw [e, LinearMap.map_smul_of_tower]
    have hD : Rqc.Drel x (E x) = w * Rqc.Drel y (E y) := by
      conv_lhs => rw [e]
      exact hE.Drel_smul hys.1.isHermitian hpos
    have hH : ((Rqc.msqrt x - Rqc.msqrt (E x)) ^ 2).trace.re =
        w * ((Rqc.msqrt y - Rqc.msqrt (E y)) ^ 2).trace.re := by
      rw [hEy]
      conv_lhs => rw [e]
      rw [msqrt_smul_nonneg hys.1 hpos.le, msqrt_smul_nonneg (hE.posSemidef _ hys.1) hpos.le, ← smul_sub, sq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hpos.le, ← sq, trace_smul,
        Complex.smul_re, smul_eq_mul]
    rw [hH, hD]
    exact mul_le_mul_of_nonneg_left (hell_le_Drel hE hys) hpos.le

end StrongKDesign
