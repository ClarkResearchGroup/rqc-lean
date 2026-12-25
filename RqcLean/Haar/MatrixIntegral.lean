import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import RqcLean.Haar.Basic
import RqcLean.Probability.Integrable

/-!
# Entrywise integrals of matrix-valued functions: `mint`

`mint μ F = (∫ F x i j ∂μ)ᵢⱼ` for a continuous `F : Ω → Matrix ι ι ℂ` on a compact probability space `Ω`, for any finite
index type `ι` (no norm on `Matrix` is needed; `ι = Fin d` for the operators on `ℂ^d`, `ι × ι` for those on
`ℂ^d ⊗ ℂ^d`).  Constants: `mint_const`. Linearity lemmas: `mint_mul_left/right`, `mint_sub`, `trace_mint`, `mint_kronecker_one`.  `integrable_of_cont(_re)` are the
two `Rqc.integrable_of_continuous` specialisations with implicit measure used by them.

The same two facts for an explicit entrywise integral `Matrix.of fun p q => ∫ x, G x p q ∂μ` of a continuous
`G : Ω → Matrix ι ι ℂ`: `trace_integral_entrywise` (the trace commutes with the integral) and
`mul_integral_entrywise` (a constant matrix on the left commutes with the integral); `mint_mul_left` and `trace_mint`
are their restatements with `mint`.

Finally the left-translation principle for entrywise integrals over a group with a left-invariant measure:
`integral_conj_invariant_of_integrable` (if `R F(U) R† = F(V U)` for all `U`, then the entrywise integral of `F`
is fixed by conjugation with `R`; any group `G` with a left-invariant measure, any finite index type, integrable
entries), and its forms for the Haar measure `haarU` of `U(d)` (`integral_conj_invariant`, continuous `F`) and for that of
`U(ι)` (`integral_conj_invariantι` in `RqcLean.Haar.Index`).  It underlies the twirls of `RqcLean.Haar.Twirl1`,
`RqcLean.Haar.Twirl2Operator` and `RqcLean.Haar.Weingarten.Basic`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc

variable {d : ℕ}

section mint

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {ι : Type*}

/-- entrywise integral of a matrix-valued function -/
def mint (F : Ω → Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => ∫ x, F x i j ∂μ

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
/-- The entrywise integral of a constant matrix over a probability space is the matrix. -/
theorem mint_const (M : Matrix ι ι ℂ) : mint μ (fun _ : Ω => M) = M := by
  ext i j
  simp [mint]

variable {μ} [Fintype ι]

theorem integrable_of_cont {f : Ω → ℂ} (hf : Continuous f) : Integrable f μ :=
  integrable_of_continuous μ hf

theorem integrable_of_cont_re {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrable_of_continuous μ hf

/-- the trace of an entrywise integral is the integral of the trace (any finite index type) -/
theorem trace_integral_entrywise {G : Ω → Matrix ι ι ℂ} (hG : Continuous G) :
    (Matrix.of fun p q => ∫ x, G x p q ∂μ).trace = ∫ x, (G x).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont (hG.matrix_elem i i)]

/-- a constant matrix on the left commutes with an entrywise integral (any finite index type) -/
theorem mul_integral_entrywise (A : Matrix ι ι ℂ) {G : Ω → Matrix ι ι ℂ}
    (hG : Continuous G) :
    A * (Matrix.of fun p q => ∫ x, G x p q ∂μ) = Matrix.of fun p q => ∫ x, (A * G x) p q ∂μ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hG.matrix_elem k j)).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

theorem mint_mul_left (A : Matrix ι ι ℂ) {F : Ω → Matrix ι ι ℂ} (hF : Continuous F) :
    A * mint μ F = mint μ (fun x => A * F x) :=
  mul_integral_entrywise A hF

theorem mint_mul_right (A : Matrix ι ι ℂ) {F : Ω → Matrix ι ι ℂ} (hF : Continuous F) :
    mint μ F * A = mint μ (fun x => F x * A) := by
  ext i j
  simp only [mint, mul_apply, of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_of_cont (hF.matrix_elem i k)).mul_const _]
  exact Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm

omit [Fintype ι] in
theorem mint_sub {F F' : Ω → Matrix ι ι ℂ} (hF : Continuous F) (hF' : Continuous F') :
    mint μ F - mint μ F' = mint μ (fun x => F x - F' x) := by
  ext i j
  simp only [mint, Matrix.sub_apply, of_apply]
  exact (integral_sub (integrable_of_cont (hF.matrix_elem i j))
    (integrable_of_cont (hF'.matrix_elem i j))).symm

theorem trace_mint {F : Ω → Matrix ι ι ℂ} (hF : Continuous F) :
    (mint μ F).trace = ∫ x, (F x).trace ∂μ :=
  trace_integral_entrywise hF

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] [Fintype ι] in
/-- `(∫ F) ⊗ 1 = ∫ (F ⊗ 1)`. -/
theorem mint_kronecker_one {κ : Type*} [DecidableEq κ] {F : Ω → Matrix ι ι ℂ} :
    mint μ F ⊗ₖ (1 : Matrix κ κ ℂ) = mint μ fun x => F x ⊗ₖ (1 : Matrix κ κ ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [mint, kroneckerMap_apply, Matrix.of_apply]
  exact (integral_mul_const _ _).symm

end mint

/-! ## Left-translation invariance of entrywise integrals -/

/-- A general invariance principle: if `F(V U) = R F(U) R†` then the entrywise integral of `F` over a group with a
left-invariant measure is fixed by conjugation with `R`. -/
theorem integral_conj_invariant_of_integrable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] {ι : Type*} [Fintype ι]
    (F : G → Matrix ι ι ℂ) (hint : ∀ a b, Integrable (fun U : G => F U a b) μ) (R : Matrix ι ι ℂ) (V : G)
    (hcov : ∀ U, R * F U * Rᴴ = F (V * U)) :
    R * (Matrix.of fun p q => ∫ U : G, F U p q ∂μ) * Rᴴ
      = Matrix.of fun p q => ∫ U : G, F U p q ∂μ := by
  ext p q
  calc (R * (Matrix.of fun p q => ∫ U : G, F U p q ∂μ) * Rᴴ) p q
      = ∑ b, (∑ a, R p a * ∫ U : G, F U a b ∂μ) * star (R q b) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    _ = ∫ U : G, ∑ b, (∑ a, R p a * F U a b) * star (R q b) ∂μ := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [integral_mul_const, integral_finsetSum]
          · refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
            rw [integral_const_mul]
          · intro a _; exact (hint a b).const_mul _
        · intro b _
          exact (integrable_finsetSum _ fun a _ => (hint a b).const_mul _).mul_const _
    _ = ∫ U : G, F (V * U) p q ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        beta_reduce
        rw [← hcov U]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = (Matrix.of fun p q => ∫ U : G, F U p q ∂μ) p q := by
        rw [integral_mul_left_eq_self (fun U : G => F U p q) V]
        rfl

/-- The invariance principle for the Haar measure of `U(d)`: if `F(V U) = R F(U) R†` for a continuous `F`, then the
entrywise integral of `F` over `haarU` is fixed by conjugation with `R`. -/
theorem integral_conj_invariant {ι : Type*} [Fintype ι]
    (F : UG d → Matrix ι ι ℂ) (hF : Continuous F) (R : Matrix ι ι ℂ) (V : UG d)
    (hcov : ∀ U, R * F U * Rᴴ = F (V * U)) :
    R * (Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU) * Rᴴ
      = Matrix.of fun p q => ∫ U : UG d, F U p q ∂haarU :=
  integral_conj_invariant_of_integrable F (fun a b => integrable_entry _ hF a b) R V hcov

end Rqc
