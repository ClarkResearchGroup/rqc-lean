import RqcLean.Haar.Basic
import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Matrix.HilbertSchmidt.Norm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-parameter unitary paths

* `pathU U K θ = U exp(θ·iK)` and `pathUG` (the same path inside `U(ι)` for Hermitian `K`): `pathU_add`, `pathU_zero`,
  `hasDerivAt_pathU`, `continuous_pathUG`, the adjoint `conjTranspose_exp_path` and conjugation `exp_conj_unitary_I`.
* `reTrCLM`: `X ↦ Re tr X` as a continuous real-linear map, for derivatives along the paths.

The index type `ι` is any finite type. Upper gradients along the paths are in
`Misc/RqcLean/Haar/Poincare/UpperGradientPath.lean`.  All declarations are in the namespace `Rqc.Poincare`.
-/

section PathDefs

open Matrix NormedSpace

namespace Rqc.Poincare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "𝕄" => Matrix ι ι ℂ

/-- `U exp(θ (i K))`, for an arbitrary matrix `U`. -/
noncomputable def pathU (U K : 𝕄) (θ : ℝ) : 𝕄 :=
  U * exp ((θ : ℂ) • (Complex.I • K))

theorem exp_smul_I_mem_unitary {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    exp ((θ : ℂ) • (Complex.I • K)) ∈ unitaryGroup ι ℂ := by
  have hs : ((θ : ℂ) • (Complex.I • K))ᴴ = -((θ : ℂ) • (Complex.I • K)) := by
    have : Kᴴ = K := hK
    simp [this, smul_neg]
  have hst : (exp ((θ : ℂ) • (Complex.I • K)))ᴴ = exp (-((θ : ℂ) • (Complex.I • K))) := by
    rw [← hs]
    exact (Matrix.exp_conjTranspose _).symm
  have hcomm : Commute ((θ : ℂ) • (Complex.I • K)) (-((θ : ℂ) • (Complex.I • K))) :=
    (Commute.refl _).neg_right
  have h1 : exp ((θ : ℂ) • (Complex.I • K)) * exp (-((θ : ℂ) • (Complex.I • K))) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel]
    simp
  have h2 : exp (-((θ : ℂ) • (Complex.I • K))) * exp ((θ : ℂ) • (Complex.I • K)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, neg_add_cancel]
    simp
  rw [mem_unitaryGroup_iff_mul_conjTranspose]
  rw [hst]
  exact h1

theorem conjTranspose_exp_path {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    (exp ((θ : ℂ) • (Complex.I • K)))ᴴ =
      exp (((-θ : ℝ) : ℂ) • (Complex.I • K)) := by
  have hs : ((θ : ℂ) • (Complex.I • K))ᴴ = ((-θ : ℝ) : ℂ) • (Complex.I • K) := by
    have : Kᴴ = K := hK
    simp [this, smul_neg]
  rw [← hs]
  exact (Matrix.exp_conjTranspose _).symm

/-- `pathU` with a Hermitian generator, as an element of `U(ι)`. -/
noncomputable def pathUG (U : Rqc.UGι ι) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    Rqc.UGι ι :=
  ⟨pathU (U : 𝕄) K θ, Submonoid.mul_mem _ U.2 (exp_smul_I_mem_unitary hK θ)⟩

theorem coe_pathUG (U : Rqc.UGι ι) {K : 𝕄} (hK : K.IsHermitian) (θ : ℝ) :
    ((pathUG U hK θ : Rqc.UGι ι) : 𝕄) = pathU (U : 𝕄) K θ := rfl

theorem pathU_add (U K : 𝕄) (s t : ℝ) :
    pathU (pathU U K s) K t = pathU U K (s + t) := by
  unfold pathU
  rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute]
  · rw [← add_smul]; push_cast; rfl
  · exact ((Commute.refl _).smul_left _).smul_right _

theorem pathU_zero (U K : 𝕄) : pathU U K 0 = U := by
  simp [pathU]

theorem exp_conj_unitary {Q : 𝕄} (hQ : Q ∈ unitaryGroup ι ℂ) (X : 𝕄) :
    Q * exp X * Qᴴ = exp (Q * X * Qᴴ) := by
  have h1 : Q * Qᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hQ
  have h2 : Q⁻¹ = Qᴴ := Matrix.inv_eq_right_inv h1
  have := Matrix.exp_conj Q X (Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (by simpa using (Matrix.isUnit_det_of_right_inverse h1)))
  rw [h2] at this
  exact this.symm

theorem exp_conj_unitary_I {Q : 𝕄} (hQ : Q ∈ unitaryGroup ι ℂ) (H : 𝕄) :
    Q * exp (Complex.I • H) * Qᴴ = exp (Complex.I • (Q * H * Qᴴ)) := by
  rw [exp_conj_unitary hQ]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]

section deriv

open scoped Matrix.Norms.Operator

theorem hasDerivAt_pathU (U K : 𝕄) (θ : ℝ) :
    HasDerivAt (pathU U K) (pathU U K θ * (Complex.I • K)) θ := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) θ).const_mul U
  have e : ∀ u : ℝ, u • (Complex.I • K) = (u : ℂ) • (Complex.I • K) := fun u =>
    (Complex.coe_smul u _).symm
  have hf : pathU U K = fun y : ℝ => U * exp (y • (Complex.I • K)) := by
    funext u; simp only [pathU, e]
  have e2 : pathU U K θ * (Complex.I • K) = U * (exp (θ • (Complex.I • K)) * (Complex.I • K)) := by
    simp only [pathU, e, Matrix.mul_assoc]
  rw [e2, hf]
  exact h

theorem continuous_pathU (K : 𝕄) : Continuous fun p : ℝ × 𝕄 => pathU p.2 K p.1 := by
  unfold pathU
  have : Continuous fun θ : ℝ => exp ((θ : ℂ) • (Complex.I • K)) :=
    (differentiable_exp_smul_const ℝ (Complex.I • K)).continuous.congr
      (fun u => by simp [Complex.coe_smul]; rfl)
  fun_prop

theorem continuous_pathUG {K : 𝕄} (hK : K.IsHermitian) :
    Continuous fun p : ℝ × Rqc.UGι ι => pathUG p.2 hK p.1 := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_pathU K).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- `X ↦ Re tr X` as a continuous `ℝ`-linear map -/
noncomputable def reTrCLM : 𝕄 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Complex.reLm.comp ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ))

end deriv

end Rqc.Poincare

end PathDefs
