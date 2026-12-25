import ExactEntropy.Fluct.Process
import RqcLean.Matrix.Eigenvalues.SpectralSum
import RqcLean.Channel.HaarStep
import RqcLean.Entropy.Klein
import RqcLean.Matrix.Eigenvalues.UnitaryInvariant

/-!
# Spectral infrastructure for the variance bound

* `unitarily_similar_of_charpoly`: Hermitian matrices with the same characteristic polynomial are
  unitarily similar (`Y = Q X Qᴴ`);
* `IsSpectral f`: `f (Q X Qᴴ) = f X` for every unitary `Q` and every matrix `X`;
  `IsSpectral.eq_of_charpoly` (Hermitian `X, Y` with equal charpoly have equal `f`),
  `IsSpectral.swap : f (M Mᴴ) = f (Mᴴ M)`, and `isSpectral_P1_step`: `Y ↦ ∫ f (K u Y) du` is spectral,
  where `K u Y = Bᴴ uᴴ Y u B = HaarStep.step B u Y` is the one-step map of `Walk.X_cons`;
* `S_eq_Sm : Fluct.S B t U = vnEntropy (Walk.X B t U)`: the bridge to the von Neumann entropy `Rqc.vnEntropy` of the core.
-/

/-! The unitarily invariant functions and the von Neumann entropy `Sm` (`Rqc.vnEntropy`) are in
`RqcLean.Matrix.Eigenvalues.UnitaryInvariant` and `RqcLean.Entropy.Klein`; what is here is walk-specific (`step_eq`,
`IsSpectral.P1`, `S_eq_Sm`). -/

open Rqc
open MeasureTheory Matrix

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- the one-step map `K u Y = Bᴴ uᴴ Y u B` (the convention of `Walk.X_cons`) -/
theorem step_eq (B : Mat) (u : Rqc.UG d) (Y : Mat) :
    HaarStep.step B u Y = Bᴴ * (u : Mat)ᴴ * Y * (u : Mat) * B := by
  unfold HaarStep.step; simp only [Matrix.mul_assoc]

/-- Haar averaging over one step produces a spectral function (for *any* `f`: left invariance of
Haar measure absorbs the conjugation). -/
theorem isSpectral_P1 (f : Mat → ℝ) (B : Mat) :
    IsSpectral (fun Y => ∫ u : Rqc.UG d, f (Bᴴ * (u : Mat)ᴴ * Y * (u : Mat) * B) ∂Rqc.haarU) := by
  intro Q hQ X
  let q : Rqc.UG d := ⟨Q, hQ⟩
  have hq : (q : Mat)ᴴ = Qᴴ := rfl
  have key : ∀ u : Rqc.UG d,
      Bᴴ * (u : Mat)ᴴ * (Q * X * Qᴴ) * (u : Mat) * B
        = Bᴴ * ((star q * u : Rqc.UG d) : Mat)ᴴ * X
            * ((star q * u : Rqc.UG d) : Mat) * B := by
    intro u
    simp only [Submonoid.coe_mul, Rqc.coe_star_unitaryGroup, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hq, Matrix.mul_assoc]
  simp_rw [key]
  exact integral_mul_left_eq_self
    (fun u : Rqc.UG d => f (Bᴴ * (u : Mat)ᴴ * X * (u : Mat) * B)) (star q)

/-- `isSpectral_P1` with the one-step map written as `HaarStep.step` -/
theorem isSpectral_P1_step (f : Mat → ℝ) (B : Mat) :
    IsSpectral (fun Y => ∫ u : Rqc.UG d, f (HaarStep.step B u Y) ∂Rqc.haarU) := by
  simp_rw [step_eq]; exact isSpectral_P1 f B

/-- bridge to the process entropy used by the `Fluct` lemmas -/
theorem S_eq_Sm (B : Mat) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Fluct.S B t U = Rqc.vnEntropy (Walk.X B t U) := by
  rw [vnEntropy_of_isHermitian (Fluct.isHermitian_X B t U)]
  rfl

end Variance
