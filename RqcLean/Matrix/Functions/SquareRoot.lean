import RqcLean.Matrix.Eigenvalues.Diagonalization
import RqcLean.Matrix.Positive.Factorization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# The square root of a complex matrix

`msqrt X = cfc Real.sqrt X` for a matrix over a finite index type; for `X ⪰ 0` it is the positive square root.

## Main results

* `msqrt_conjTranspose`: `√X` is Hermitian; `msqrt_eq_eig`: its form in the eigenbasis of a Hermitian `X`;
* `msqrt_eq_cfc_sqrt`: `msqrt X` is Mathlib's `CFC.sqrt X` for `X ⪰ 0`;
* `msqrt_mul_msqrt_of_posSemidef`, `msqrt_posSemidef`: `√X √X = X` and `√X ⪰ 0` for `X ⪰ 0`;
* `StrongKDesign.msqrt_eq_of_sq`: `√(Y Y) = Y` for `Y ⪰ 0`;
* `StrongKDesign.msqrt_smul_nonneg`: `√(w X) = √w √X` for `X ⪰ 0` and `w ≥ 0`;
* `commute_msqrt`: a matrix that commutes with `X` commutes with `√X`.

Covariance under a unitary is `msqrt_conj_unitary` in `RqcLean/Entropy/Weighted/Hellinger.lean`; monotonicity and concavity
are in `RqcLean/Matrix/Functions/OperatorJensen.lean`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-- The matrix square root `√X = cfc Real.sqrt X` (the positive square root for `X ⪰ 0`). -/
def msqrt (X : Mat) : Mat := cfc Real.sqrt X

theorem msqrt_conjTranspose (X : Mat) : (msqrt X)ᴴ = msqrt X :=
  (cfc_predicate Real.sqrt X : IsSelfAdjoint (cfc Real.sqrt X)).star_eq

theorem msqrt_eq_eig {X : Mat} (hX : X.IsHermitian) :
    msqrt X = (hX.eigenvectorUnitary : Mat) *
      diagonal (fun i => ((Real.sqrt (hX.eigenvalues i) : ℝ) : ℂ)) * (hX.eigenvectorUnitary : Mat)ᴴ := by
  rw [msqrt, hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

theorem commute_msqrt {A X : Mat} (h : Commute A X) : Commute A (msqrt X) :=
  (Commute.cfc_real h.symm Real.sqrt).symm

theorem msqrt_eq_isHermitian_cfc {B : Mat} (hB : B.IsHermitian) : msqrt B = hB.cfc Real.sqrt := by
  rw [msqrt]
  exact hB.cfc_eq _

section Sqrt
open scoped Matrix.Norms.L2Operator MatrixOrder

theorem msqrt_eq_cfc_sqrt {B : Mat} (hB : B.PosSemidef) : msqrt B = CFC.sqrt B := by
  rw [msqrt_eq_isHermitian_cfc hB.1, ← hB.1.cfc_eq, CFC.sqrt_eq_real_sqrt B (Matrix.nonneg_iff_posSemidef.mpr hB)]
  exact (cfcₙ_eq_cfc (f := Real.sqrt) (a := B) (hf := Real.continuous_sqrt.continuousOn)
    (hf0 := Real.sqrt_zero)).symm

theorem msqrt_mul_msqrt_of_posSemidef {B : Mat} (hB : B.PosSemidef) : msqrt B * msqrt B = B := by
  rw [msqrt_eq_cfc_sqrt hB]
  exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)

theorem msqrt_posSemidef {B : Mat} (hB : B.PosSemidef) : (msqrt B).PosSemidef := by
  rw [msqrt_eq_cfc_sqrt hB]
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)

end Sqrt

end Rqc

namespace StrongKDesign

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite square root is the square root. -/
theorem msqrt_eq_of_sq {X Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) (h : Y * Y = X) : Rqc.msqrt X = Y := by
  have hX : X.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Y
    rwa [hY.isHermitian.eq, h] at this
  rw [Rqc.msqrt_eq_cfc_sqrt hX]
  exact CFC.sqrt_unique h (Matrix.nonneg_iff_posSemidef.2 hY)

theorem msqrt_smul_nonneg {X : Matrix ι ι ℂ} (hX : X.PosSemidef) {w : ℝ} (hw : 0 ≤ w) :
    Rqc.msqrt (w • X) = Real.sqrt w • Rqc.msqrt X := by
  have hs : (Rqc.msqrt X).PosSemidef := Rqc.msqrt_posSemidef hX
  refine msqrt_eq_of_sq (hs.smul (Real.sqrt_nonneg _)) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hw, Rqc.msqrt_mul_msqrt_of_posSemidef hX]

end StrongKDesign
