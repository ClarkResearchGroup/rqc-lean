import ExactEntropy.Fluct.Process
import ExactEntropy.Rate.ZStep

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

open MeasureTheory Matrix

noncomputable section

namespace Variance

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

/-- the one-step map `K u Y = Bᴴ uᴴ Y u B` (the convention of `Rate.X_cons`) -/
theorem step_eq (B : Mat) (u : HaarTwirl.UG d) (Y : Mat) :
    HaarTwirl.step B u Y = Bᴴ * star (u : Mat) * Y * (u : Mat) * B := by
  unfold HaarTwirl.step; rw [Matrix.star_eq_conjTranspose]; simp only [Matrix.mul_assoc]

/-- Haar averaging over one step produces a spectral function (for *any* `f`: left invariance of
Haar measure absorbs the conjugation). -/
theorem isSpectral_P1 (f : Mat → ℝ) (B : Mat) :
    IsSpectral (fun Y => ∫ u : HaarTwirl.UG d, f (Bᴴ * star (u : Mat) * Y * (u : Mat) * B) ∂HaarTwirl.haarU) := by
  intro Q hQ X
  let q : HaarTwirl.UG d := ⟨Q, hQ⟩
  have hq : star (q : Mat) = Qᴴ := rfl
  have key : ∀ u : HaarTwirl.UG d,
      Bᴴ * star (u : Mat) * (Q * X * Qᴴ) * (u : Mat) * B
        = Bᴴ * star ((star q * u : HaarTwirl.UG d) : Mat) * X
            * ((star q * u : HaarTwirl.UG d) : Mat) * B := by
    intro u
    simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, hq,
      ← Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp_rw [key]
  exact integral_mul_left_eq_self
    (fun u : HaarTwirl.UG d => f (Bᴴ * star (u : Mat) * X * (u : Mat) * B)) (star q)

theorem IsSpectral.P1 {f : Mat → ℝ} (_hf : IsSpectral f) (B : Mat) :
    IsSpectral (fun Y => ∫ u : HaarTwirl.UG d, f (Bᴴ * star (u : Mat) * Y * (u : Mat) * B)
      ∂HaarTwirl.haarU) :=
  isSpectral_P1 f B

/-- `isSpectral_P1` with the one-step map written as `HaarTwirl.step` -/
theorem isSpectral_P1_step (f : Mat → ℝ) (B : Mat) :
    IsSpectral (fun Y => ∫ u : HaarTwirl.UG d, f (HaarTwirl.step B u Y) ∂HaarTwirl.haarU) := by
  simp_rw [step_eq]; exact isSpectral_P1 f B

/-! ## The entropy of a matrix -/

/-- entropy `−Σ (λᵢ/Σλ) log(λᵢ/Σλ)` of a real vector (the formula of `Fluct.S`) -/
def entVec (lam : Fin d → ℝ) : ℝ :=
  -∑ i, (lam i / ∑ j, lam j) * Real.log (lam i / ∑ j, lam j)

/-- von Neumann entropy of `X / tr X` (`0` if `X` is not Hermitian) -/
def Sm (X : Mat) : ℝ :=
  if h : X.IsHermitian then entVec h.eigenvalues else 0

theorem Sm_of_isHermitian {X : Mat} (hX : X.IsHermitian) : Sm X = entVec hX.eigenvalues := by
  simp [Sm, hX]

/-- `Sm` through `Spectral.specSum` (useful for continuity) -/
theorem Sm_eq_specSum (X : Mat) :
    Sm X = -Spectral.specSum
      (fun x => x / Spectral.specSum id X * Real.log (x / Spectral.specSum id X)) X := by
  by_cases hX : X.IsHermitian
  · simp [Sm, Spectral.specSum, hX, entVec]
  · simp [Sm, Spectral.specSum, hX]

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

theorem Sm_spectral : IsSpectral (Sm (d := d)) := by
  intro Q hQ X
  by_cases hX : X.IsHermitian
  · have hY := (isHermitian_conj_iff hQ X).mpr hX
    rw [Sm_of_isHermitian hX, Sm_of_isHermitian hY,
      (hY.eigenvalues_eq_eigenvalues_iff hX).mpr (charpoly_conj hQ X)]
  · have hY : ¬ (Q * X * Qᴴ).IsHermitian := fun h => hX ((isHermitian_conj_iff hQ X).mp h)
    simp [Sm, hX, hY]

/-- bridge to the process entropy used by the `Fluct`/`Rate` lemmas -/
theorem S_eq_Sm (B : Mat) (t : ℕ) (U : Fin t → HaarTwirl.UG d) :
    Fluct.S B t U = Sm (Walk.X B t U) := by
  rw [Sm_of_isHermitian (Fluct.isHermitian_X B t U)]
  rfl

end Variance

#print axioms Variance.unitarily_similar_of_charpoly
#print axioms Variance.IsSpectral.swap
#print axioms Variance.IsSpectral.P1
#print axioms Variance.isSpectral_P1_step
#print axioms Variance.Sm_spectral
#print axioms Variance.Sm_eq_specSum
#print axioms Variance.S_eq_Sm
