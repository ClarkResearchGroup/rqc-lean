import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import RqcLean.Haar.Basic
import RqcLean.Probability.Integrable

/-!
# Entrywise integrals of matrix-valued functions: `mint`

`mint μ F = (∫ F x i j ∂μ)ᵢⱼ` for a continuous `F : Ω → Matrix (Fin d) (Fin d) ℂ` on a compact probability
space `Ω` (no norm on `Matrix` is needed).  Linearity lemmas: `mint_mul_left/right`, `mint_sub`,
`trace_mint`.  `integrable_of_cont(_re)` are the two `Rqc.integrable_of_continuous` specialisations with
implicit measure used by them.

The same two facts for an entrywise integral `Matrix.of fun p q => ∫ x, G x p q ∂μ` of a continuous
`G : Ω → Matrix ι ι ℂ` over an arbitrary finite index type `ι` (the operators on `ℂ^d ⊗ ℂ^d` or on
`(ℂ^d)^{⊗k}`, which `mint` does not cover): `trace_integral_entrywise` (the trace commutes with the
integral) and `mul_integral_entrywise` (a constant matrix on the left commutes with the integral).

Finally the left-translation principle for entrywise Haar integrals over `U(d)`:
`integral_conj_invariant` (if `R F(U) R† = F(V U)` for all `U`, then the entrywise integral of `F` over
`haarU` is fixed by conjugation with `R`; any finite index type, any continuous matrix-valued `F`).  It
underlies the twirls of `RqcLean.Haar.Twirl1`, `RqcLean.Haar.Twirl2Operator` and
`RqcLean.Haar.Weingarten.Basic`.
-/

open MeasureTheory Matrix

noncomputable section

namespace Rqc

variable {d : ℕ}

section mint

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- entrywise integral of a matrix-valued function -/
def mint (F : Ω → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => ∫ x, F x i j ∂μ

variable {μ}

theorem integrable_of_cont {f : Ω → ℂ} (hf : Continuous f) : Integrable f μ :=
  integrable_of_continuous μ hf

theorem integrable_of_cont_re {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrable_of_continuous μ hf

/-- the trace of an entrywise integral is the integral of the trace (any finite index type) -/
theorem trace_integral_entrywise {ι : Type*} [Fintype ι] {G : Ω → Matrix ι ι ℂ} (hG : Continuous G) :
    (Matrix.of fun p q => ∫ x, G x p q ∂μ).trace = ∫ x, (G x).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont (hG.matrix_elem i i)]

/-- a constant matrix on the left commutes with an entrywise integral (any finite index type) -/
theorem mul_integral_entrywise {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) {G : Ω → Matrix ι ι ℂ}
    (hG : Continuous G) :
    A * (Matrix.of fun p q => ∫ x, G x p q ∂μ) = Matrix.of fun p q => ∫ x, (A * G x) p q ∂μ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hG.matrix_elem k j)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

theorem mint_mul_left (A : Matrix (Fin d) (Fin d) ℂ) {F : Ω → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) :
    A * mint μ F = mint μ (fun x => A * F x) :=
  mul_integral_entrywise A hF

theorem mint_mul_right (A : Matrix (Fin d) (Fin d) ℂ) {F : Ω → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) :
    mint μ F * A = mint μ (fun x => F x * A) := by
  ext i j
  simp only [mint, mul_apply, of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hF.matrix_elem i k)).mul_const _]
  exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

theorem mint_sub {F F' : Ω → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) (hF' : Continuous F') :
    mint μ F - mint μ F' = mint μ (fun x => F x - F' x) := by
  ext i j
  simp only [mint, Matrix.sub_apply, of_apply]
  exact (integral_sub (integrable_of_cont (hF.matrix_elem i j))
    (integrable_of_cont (hF'.matrix_elem i j))).symm

theorem trace_mint {F : Ω → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) :
    (mint μ F).trace = ∫ x, (F x).trace ∂μ :=
  trace_integral_entrywise hF

end mint

/-! ## Left-translation invariance of entrywise Haar integrals -/

/-- A general invariance principle: if `F(V U) = R F(U) R†` then the entrywise integral of `F`
is fixed by conjugation with `R`. -/
theorem integral_conj_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : UG d → Matrix ι ι ℂ) (hF : Continuous F) (R : Matrix ι ι ℂ) (V : UG d)
    (hcov : ∀ U, R * F U * Rᴴ = F (V * U)) :
    R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * Rᴴ
      = Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU := by
  ext p q
  have hint : ∀ a b, Integrable (fun U : UG d => F U a b) haarU :=
    fun a b => integrable_entry _ hF a b
  calc (R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * Rᴴ) p q
      = ∑ b, (∑ a, R p a * ∫ U : UG d, F U a b ∂haarU) * star (R q b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    _ = ∫ U : UG d, ∑ b, (∑ a, R p a * F U a b) * star (R q b) ∂haarU := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, integral_finsetSum]
          · refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
            rw [integral_const_mul]
          · intro a _; exact (hint a b).const_mul _
        · intro b _
          exact (integrable_finsetSum _ fun a _ => (hint a b).const_mul _).mul_const _
    _ = ∫ U : UG d, F (V * U) p q ∂haarU := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        beta_reduce
        rw [← hcov U]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) p q := by
        rw [integral_mul_left_eq_self (fun U : UG d => F U p q) V]
        rfl

end Rqc
