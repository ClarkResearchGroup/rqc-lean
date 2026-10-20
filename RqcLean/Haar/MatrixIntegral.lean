import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entrywise integrals of matrix-valued functions: `mint`

`mint μ F = (∫ F x i j ∂μ)ᵢⱼ` for a continuous `F : Ω → Matrix (Fin d) (Fin d) ℂ` on a compact probability
space `Ω` (no norm on `Matrix` is needed).  Linearity lemmas: `mint_mul_left/right`, `mint_sub`,
`trace_mint`.  `integrable_of_cont(_re)` are the two continuous-on-compact integrability lemmas with
implicit measure used by them (call sites: `Route2/{Gradient,RUpperGrad}`).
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
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_of_cont_re {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mint_mul_left (A : Matrix (Fin d) (Fin d) ℂ) {F : Ω → Matrix (Fin d) (Fin d) ℂ} (hF : Continuous F) :
    A * mint μ F = mint μ (fun x => A * F x) := by
  ext i j
  simp only [mint, mul_apply, of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hF.matrix_elem k j)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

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
    (mint μ F).trace = ∫ x, (F x).trace ∂μ := by
  simp only [trace, diag, mint, of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont (hF.matrix_elem i i)]

end mint

end Rqc
