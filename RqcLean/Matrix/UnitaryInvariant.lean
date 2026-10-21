import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Unitarily invariant functions of a matrix

* `Rqc.unitarily_similar_of_charpoly`: Hermitian matrices with the same characteristic polynomial are unitarily
  similar (`Y = Q X Qᴴ`);
* `Rqc.IsSpectral f`: `f (Q X Qᴴ) = f X` for every unitary `Q` and every matrix `X`;
  `IsSpectral.eq_of_charpoly` (Hermitian `X, Y` with equal characteristic polynomial have equal `f`) and
  `IsSpectral.swap : f (M Mᴴ) = f (Mᴴ M)`;
* `Rqc.isHermitian_conj_iff`, `Rqc.charpoly_conj`: conjugation by a unitary preserves Hermiticity and the
  characteristic polynomial;
* `Rqc.eig_mul_conj_eq`: `B Bᴴ` and `Bᴴ B` have the same eigenvalues.

Mathlib only; the walk-specific consequences (`IsSpectral.P1`, `isSpectral_P1_step`) stay in `ExactEntropy`.
-/

noncomputable section

namespace Rqc

section
open Matrix
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## Unitary similarity from equal characteristic polynomials -/

/-- Hermitian matrices with equal characteristic polynomials are unitarily similar. -/
theorem unitarily_similar_of_charpoly {X Y : Mat} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : X.charpoly = Y.charpoly) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin d) ℂ, Y = Q * X * Qᴴ := by
  have he : hX.eigenvalues = hY.eigenvalues := (hX.eigenvalues_eq_eigenvalues_iff hY).mpr h
  set D : Mat := diagonal (RCLike.ofReal ∘ hX.eigenvalues) with hD
  set P : Mat := (hX.eigenvectorUnitary : Mat)
  set R : Mat := (hY.eigenvectorUnitary : Mat)
  have hXs : X = P * D * star P := by
    have := hX.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at this
  have hYs : Y = R * D * star R := by
    have := hY.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at this
    rw [hD, he]; exact this
  have hP : star P * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  refine ⟨R * star P, Submonoid.mul_mem _ hY.eigenvectorUnitary.2
    (star hX.eigenvectorUnitary).2, ?_⟩
  rw [← Matrix.star_eq_conjTranspose, star_mul, star_star, hYs, hXs]
  calc R * D * star R = R * (star P * P) * D * (star P * P) * star R := by
        rw [hP, Matrix.mul_one, Matrix.mul_one]
    _ = R * star P * (P * D * star P) * (P * star R) := by simp only [Matrix.mul_assoc]

/-! ## Spectral functions -/

/-- `f` is invariant under unitary conjugation. -/
def IsSpectral (f : Mat → ℝ) : Prop :=
  ∀ Q ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ X : Mat, f (Q * X * Qᴴ) = f X

theorem IsSpectral.eq_of_charpoly {f : Mat → ℝ} (hf : IsSpectral f) {X Y : Mat}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X.charpoly = Y.charpoly) : f X = f Y := by
  obtain ⟨Q, hQ, rfl⟩ := unitarily_similar_of_charpoly hX hY h
  exact (hf Q hQ X).symm

/-- the swap `f (M Mᴴ) = f (Mᴴ M)` for spectral `f` -/
theorem IsSpectral.swap {f : Mat → ℝ} (hf : IsSpectral f) (M : Mat) :
    f (M * Mᴴ) = f (Mᴴ * M) :=
  hf.eq_of_charpoly (isHermitian_mul_conjTranspose_self M) (isHermitian_conjTranspose_mul_self M)
    (charpoly_mul_comm _ _)

theorem isHermitian_conj_iff {Q : Mat} (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) (X : Mat) :
    (Q * X * Qᴴ).IsHermitian ↔ X.IsHermitian := by
  have hQ1 : Qᴴ * Q = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hQ
  constructor
  · intro h
    have h2 := isHermitian_conjTranspose_mul_mul Q h
    have : Qᴴ * (Q * X * Qᴴ) * Q = X := by
      simp only [← Matrix.mul_assoc, hQ1, Matrix.one_mul]
      rw [Matrix.mul_assoc, hQ1, Matrix.mul_one]
    rwa [this] at h2
  · intro h
    have := isHermitian_mul_mul_conjTranspose Q h
    exact this

theorem charpoly_conj {Q : Mat} (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) (X : Mat) :
    (Q * X * Qᴴ).charpoly = X.charpoly := by
  have hQ1 : Qᴴ * Q = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hQ
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hQ1, Matrix.mul_one]

/-- `B Bᴴ` and `Bᴴ B` have the same eigenvalues -/
theorem eig_mul_conj_eq (B : Mat) :
    (isHermitian_mul_conjTranspose_self B).eigenvalues =
      (isHermitian_conjTranspose_mul_self B).eigenvalues :=
  ((isHermitian_mul_conjTranspose_self B).eigenvalues_eq_eigenvalues_iff
    (isHermitian_conjTranspose_mul_self B)).mpr (charpoly_mul_comm _ _)

end

end Rqc

end
