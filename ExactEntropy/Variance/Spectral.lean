import ExactEntropy.Fluct.Process
import ExactEntropy.Rate.ZStep
import RqcLean.Matrix.SpecSum
import ExactEntropy.HaarStep
import RqcLean.Matrix.Klein
import RqcLean.Matrix.UnitaryInvariant

/-!
# Spectral infrastructure for the variance bound

* `unitarily_similar_of_charpoly`: Hermitian matrices with the same characteristic polynomial are
  unitarily similar (`Y = Q X Qᴴ`);
* `IsSpectral f`: `f (Q X Qᴴ) = f X` for every unitary `Q` and every matrix `X`;
  `IsSpectral.eq_of_charpoly` (Hermitian `X, Y` with equal charpoly have equal `f`),
  `IsSpectral.swap : f (M Mᴴ) = f (Mᴴ M)`, and `IsSpectral.P1`: `Y ↦ ∫ f (K u Y) du` is spectral,
  where `K u Y = Bᴴ uᴴ Y u B = HaarTwirl.step B u Y` is the one-step map of `Rate.X_cons`;
* `Sm X`: the von Neumann entropy of `X / tr X` (total: `0` off the Hermitian matrices),
  `Sm_spectral`, `Sm_eq_specSum`, and the bridge `S_eq_Sm : Fluct.S B t U = Sm (Walk.X B t U)`.
-/

/-! **W3**: The unitarily invariant functions and the von Neumann entropy `Sm` moved to `RqcLean.Matrix.UnitaryInvariant` and `RqcLean.Matrix.Klein` (W3); what remains here is walk-specific (`step_eq`, `IsSpectral.P1`, `S_eq_Sm`). -/

open Rqc
open MeasureTheory Matrix

noncomputable section

namespace Variance

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- the one-step map `K u Y = Bᴴ uᴴ Y u B` (the convention of `Rate.X_cons`) -/
theorem step_eq (B : Mat) (u : Rqc.UG d) (Y : Mat) :
    HaarTwirl.step B u Y = Bᴴ * star (u : Mat) * Y * (u : Mat) * B := by
  unfold HaarTwirl.step; rw [Matrix.star_eq_conjTranspose]; simp only [Matrix.mul_assoc]

/-- Haar averaging over one step produces a spectral function (for *any* `f`: left invariance of
Haar measure absorbs the conjugation). -/
theorem isSpectral_P1 (f : Mat → ℝ) (B : Mat) :
    IsSpectral (fun Y => ∫ u : Rqc.UG d, f (Bᴴ * star (u : Mat) * Y * (u : Mat) * B) ∂Rqc.haarU) := by
  intro Q hQ X
  let q : Rqc.UG d := ⟨Q, hQ⟩
  have hq : star (q : Mat) = Qᴴ := rfl
  have key : ∀ u : Rqc.UG d,
      Bᴴ * star (u : Mat) * (Q * X * Qᴴ) * (u : Mat) * B
        = Bᴴ * star ((star q * u : Rqc.UG d) : Mat) * X
            * ((star q * u : Rqc.UG d) : Mat) * B := by
    intro u
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, hq,
      ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp_rw [key]
  exact integral_mul_left_eq_self
    (fun u : Rqc.UG d => f (Bᴴ * star (u : Mat) * X * (u : Mat) * B)) (star q)

theorem IsSpectral.P1 {f : Mat → ℝ} (_hf : IsSpectral f) (B : Mat) :
    IsSpectral (fun Y => ∫ u : Rqc.UG d, f (Bᴴ * star (u : Mat) * Y * (u : Mat) * B)
      ∂Rqc.haarU) :=
  isSpectral_P1 f B

/-- `isSpectral_P1` with the one-step map written as `HaarTwirl.step` -/
theorem isSpectral_P1_step (f : Mat → ℝ) (B : Mat) :
    IsSpectral (fun Y => ∫ u : Rqc.UG d, f (HaarTwirl.step B u Y) ∂Rqc.haarU) := by
  simp_rw [step_eq]; exact isSpectral_P1 f B

/-- bridge to the process entropy used by the `Fluct`/`Rate` lemmas -/
theorem S_eq_Sm (B : Mat) (t : ℕ) (U : Fin t → Rqc.UG d) :
    Fluct.S B t U = Rqc.vnEntropy (Walk.X B t U) := by
  rw [Sm_of_isHermitian (Fluct.isHermitian_X B t U)]
  rfl

end Variance

#print axioms Variance.IsSpectral.P1
#print axioms Variance.isSpectral_P1_step
#print axioms Variance.S_eq_Sm
