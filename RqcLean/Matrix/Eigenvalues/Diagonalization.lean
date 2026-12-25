import RqcLean.Matrix.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Spectral frames and diagonal algebra `U diag(x) U*`

`spec_eq`, `eig_conj_self`, `eig_unitary`, `eig_unitary'`, `re_trace_mul_conj_diagonal`, the `conjDiag` algebra and
`real_smul_eq` hold for any finite index type `ι`; the other results are stated for `Fin d`.

* `Rqc.spec_eq`: the spectral theorem `X = V diag(λ) V*` for Hermitian `X` (the one canonical statement),
  `eig_conj_self : Vᴴ X V = diag λ`, `eig_unitary`, `eig_unitary'`, `re_trace_mul_conj_diagonal`, `inv_diag`,
  `exists_diag_pd`, `exists_factor_of_posDef`;
* `Rqc.conjDiag U x = U diag(x) U*` with the lemmas `conjDiag_mul_conjDiag`, `trace_conjDiag`, `conjDiag_one`,
  `conjDiag_add_smul_one`, `smul_conjDiag`, `trace_mul_conjDiag`, `re_trace_sandwich_conjDiag`; `real_smul_eq`;
* in the eigenbasis of a Hermitian matrix: `conjDiag_mul_conjDiag_real`, `one_eq_conjDiag`, `one_eq_conjDiag_real`,
  `re_trace_eq_sum_eigenvalues` (`re tr X = Σ λᵢ`), and the projections `eigProj hρ j = uⱼ uⱼᴴ` onto the eigenvectors
  with `sum_eigProj` and `eq_sum_eigProj` (`ρ = Σ λⱼ uⱼ uⱼᴴ`);
* the frame `F = V diag(√λ)` of a positive semidefinite `σ` (`frame`, `frame_mul_conjTranspose`,
  `conjTranspose_frame_mul`) and the Gram-matrix identities `frame_pow`, `trace_gram_word`, `trace_gram_mul`,
  `trace_gram_pow`, `trace_conj_pow_eq_gram`.
-/

noncomputable section

namespace Rqc

section
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "𝕄" => Matrix (ι) (ι) ℂ

/-! ## Diagonalisation -/

/-- **Spectral theorem**: `X = V diag(λ) V*` for Hermitian `X`, `V = eigenvectorUnitary`. -/
theorem spec_eq {X : 𝕄} (hX : X.IsHermitian) :
    X = (Matrix.IsHermitian.eigenvectorUnitary hX : 𝕄) *
      diagonal (fun i => ((Matrix.IsHermitian.eigenvalues hX i : ℝ) : ℂ)) *
      (Matrix.IsHermitian.eigenvectorUnitary hX : 𝕄)ᴴ := by
  conv_lhs => rw [Matrix.IsHermitian.spectral_theorem hX]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

end

section
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix (ι) (ι) ℂ

/-- `Vᴴ X V = diag λ` -/
theorem eig_conj_self {X : Mat} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Mat)ᴴ * X * (hX.eigenvectorUnitary : Mat)
      = diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
  have h := hX.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at h
  have h' : (hX.eigenvectorUnitary : Mat)ᴴ * X * (hX.eigenvectorUnitary : Mat)
      = diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
    simp only [Unitary.coe_star, star_star] at h
    exact h
  simpa [Function.comp_def] using h'

/-- the eigenvector matrix is unitary: `Vᴴ V = 1` -/
theorem eig_unitary {X : Mat} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Mat)ᴴ * (hX.eigenvectorUnitary : Mat) = 1 :=
  conjTranspose_mul_self_of_mem_unitaryGroup hX.eigenvectorUnitary.2

/-- the eigenvector matrix is unitary: `V Vᴴ = 1` -/
theorem eig_unitary' {X : Mat} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Mat) * (hX.eigenvectorUnitary : Mat)ᴴ = 1 :=
  mul_conjTranspose_self_of_mem_unitaryGroup hX.eigenvectorUnitary.2

/-- `re tr(Y V diag(f) Vᴴ) = Σⱼ re(VᴴYV)ⱼⱼ fⱼ` (any `V`) -/
theorem re_trace_mul_conj_diagonal (Y V : Mat) (f : ι → ℝ) :
    (Y * (V * diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace.re
      = ∑ j, ((Vᴴ * Y * V) j j).re * f j := by
  have e : (Y * (V * diagonal (fun i => (f i : ℂ)) * Vᴴ)).trace
      = (Vᴴ * Y * V * diagonal (fun i => (f i : ℂ))).trace := by
    have h := Matrix.trace_mul_comm (Y * V * diagonal (fun i => (f i : ℂ))) Vᴴ
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  rw [e, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag, Matrix.mul_diagonal]

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

/-! ## The diagonal formula -/

/-- the inverse of `V diag(x) V*` for a unitary `V` and a nowhere vanishing `x` -/
theorem inv_diag {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) {x : Fin d → ℝ} (hx : ∀ i, x i ≠ 0) :
    (V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ)⁻¹ =
      V * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * Vᴴ := by
  have h1 : Vᴴ * V = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hV
  have h2 : V * Vᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hV
  refine Matrix.inv_eq_right_inv ?_
  have hd : diagonal (fun i => ((x i : ℝ) : ℂ)) * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    have := hx i
    simp [this]
  calc V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ *
        (V * diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ)) * Vᴴ)
      = V * (diagonal (fun i => ((x i : ℝ) : ℂ)) * (Vᴴ * V) *
          diagonal (fun i => (((x i)⁻¹ : ℝ) : ℂ))) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, hd, Matrix.mul_one, h2]

/-- PD matrices are unitarily diagonalisable with positive spectrum -/
theorem exists_diag_pd {X : 𝕄} (hX : X.PosDef) :
    ∃ V : 𝕄, V ∈ unitaryGroup (Fin d) ℂ ∧ ∃ x : Fin d → ℝ, (∀ i, 0 < x i) ∧
      X = V * diagonal (fun i => ((x i : ℝ) : ℂ)) * Vᴴ :=
  ⟨_, (Matrix.IsHermitian.eigenvectorUnitary hX.1).2, _, hX.eigenvalues_pos, spec_eq hX.1⟩

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-- A positive definite `Y` factors as `G Gᴴ` with `G` invertible. -/
theorem exists_factor_of_posDef {Y : Mat} (hY : Y.PosDef) :
    ∃ G : Mat, Y = G * Gᴴ ∧ IsUnit G.det := by
  have hH : Y.IsHermitian := hY.isHermitian
  set P : Mat := (hH.eigenvectorUnitary : Mat) with hP
  set s : Fin d → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs'
  have hpos : ∀ i, 0 < hH.eigenvalues i := hY.eigenvalues_pos
  have hs0 : ∀ i, s i ≠ 0 := fun i => (Real.sqrt_pos.2 (hpos i)).ne'
  have hPP : P * Pᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hH.eigenvectorUnitary.2
  have hPP' : Pᴴ * P = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hH.eigenvectorUnitary.2
  refine ⟨P * diagonal (fun i => ((s i : ℝ) : ℂ)), ?_, ?_⟩
  · rw [conjTranspose_mul, diagonal_conjTranspose]
    have hd : star (fun i => ((s i : ℝ) : ℂ)) = fun i => ((s i : ℝ) : ℂ) := by
      funext i; simp
    rw [hd]
    have hdd : diagonal (fun i => ((s i : ℝ) : ℂ)) * diagonal (fun i => ((s i : ℝ) : ℂ)) =
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1; funext i
      rw [← Complex.ofReal_mul, hs', Real.mul_self_sqrt (hpos i).le]
    calc Y = P * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Pᴴ := spec_eq hH
      _ = _ := by rw [← hdd]; simp only [Matrix.mul_assoc]
  · refine isUnit_det_of_right_inverse (B := diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ)) * Pᴴ) ?_
    have : diagonal (fun i => ((s i : ℝ) : ℂ)) * diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hs0 i), Complex.ofReal_one]
    calc P * diagonal (fun i => ((s i : ℝ) : ℂ)) * (diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ)) * Pᴴ)
        = P * (diagonal (fun i => ((s i : ℝ) : ℂ)) * diagonal (fun i => (((s i)⁻¹ : ℝ) : ℂ))) *
            Pᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [this, Matrix.mul_one, hPP]

end

section
open MeasureTheory Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix (ι) (ι) ℂ

/-! ## Diagonal algebra in a fixed unitary frame -/

/-- `U diag(x) U*` for a real vector `x` -/
def conjDiag (U : Mat) (x : ι → ℝ) : Mat := U * diagonal (fun i => ((x i : ℝ) : ℂ)) * Uᴴ

/-- `conjDiag U` is multiplicative: `(U diag x U*)(U diag y U*) = U diag(x y) U*` for unitary `U` -/
theorem conjDiag_mul_conjDiag {U : Mat} (hU : U ∈ unitaryGroup (ι) ℂ) (x y : ι → ℝ) :
    Rqc.conjDiag U x * Rqc.conjDiag U y = Rqc.conjDiag U (fun i => x i * y i) := by
  have h : Uᴴ * U = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  unfold Rqc.conjDiag
  calc U * diagonal (fun i => ((x i : ℝ) : ℂ)) * Uᴴ * (U * diagonal (fun i => ((y i : ℝ) : ℂ)) * Uᴴ)
      = U * diagonal (fun i => ((x i : ℝ) : ℂ)) * (Uᴴ * U) * diagonal (fun i => ((y i : ℝ) : ℂ))
          * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
      congr 3; funext i; push_cast; ring

/-- `tr(U diag x U*) = Σ xᵢ` for unitary `U` -/
theorem trace_conjDiag {U : Mat} (hU : U ∈ unitaryGroup (ι) ℂ) (x : ι → ℝ) :
    (Rqc.conjDiag U x).trace = ((∑ i, x i : ℝ) : ℂ) := by
  have h : Uᴴ * U = 1 := conjTranspose_mul_self_of_mem_unitaryGroup hU
  unfold Rqc.conjDiag
  rw [trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, trace_diagonal]
  push_cast; rfl

/-- `U diag(x) U*` is Hermitian for real `x` -/
theorem conjTranspose_conjDiag (U : Mat) (x : ι → ℝ) : (Rqc.conjDiag U x)ᴴ = Rqc.conjDiag U x := by
  unfold Rqc.conjDiag
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  have : (star fun i => ((x i : ℝ) : ℂ)) = fun i => ((x i : ℝ) : ℂ) := by
    funext i; simp
  rw [this]

/-- `U diag(x) U* + c = U diag(x + c) U*` for unitary `U` -/
theorem conjDiag_add_smul_one {U : Mat} (hU : U ∈ unitaryGroup (ι) ℂ) (x : ι → ℝ) (c : ℝ) :
    Rqc.conjDiag U x + (c : ℂ) • (1 : Mat) = Rqc.conjDiag U (fun i => x i + c) := by
  have h : U * Uᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hU
  have e : (c : ℂ) • (1 : Mat) = U * diagonal (fun _ => (c : ℂ)) * Uᴴ := by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h]
  unfold Rqc.conjDiag
  rw [e, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  congr 3; funext i; push_cast; rfl

/-- `r · U diag(x) U* = U diag(r x) U*` -/
theorem smul_conjDiag (U : Mat) (x : ι → ℝ) (r : ℝ) :
    (r : ℂ) • Rqc.conjDiag U x = Rqc.conjDiag U (fun i => r * x i) := by
  unfold Rqc.conjDiag
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

/-- `tr(Y · U diag(c) U*) = Σ λᵢ cᵢ` for `Y = U diag(λ) U*` -/
theorem trace_mul_conjDiag {Y U : Mat} (hU : U ∈ unitaryGroup (ι) ℂ) {lam c : ι → ℝ}
    (hYe : Y = Rqc.conjDiag U lam) : (Y * Rqc.conjDiag U c).trace = ((∑ i, lam i * c i : ℝ) : ℂ) := by
  subst hYe; rw [conjDiag_mul_conjDiag hU, trace_conjDiag hU]

/-- `re tr(Y C Y C) = Σ λᵢ² cᵢ²` for `Y = U diag(λ) U*`, `C = U diag(c) U*` -/
theorem re_trace_sandwich_conjDiag {Y U : Mat} (hU : U ∈ unitaryGroup (ι) ℂ) {lam c : ι → ℝ}
    (hYe : Y = Rqc.conjDiag U lam) :
    (Y * Rqc.conjDiag U c * Y * Rqc.conjDiag U c).trace.re = ∑ i, lam i ^ 2 * c i ^ 2 := by
  subst hYe
  rw [conjDiag_mul_conjDiag hU, conjDiag_mul_conjDiag hU, conjDiag_mul_conjDiag hU, trace_conjDiag hU, Complex.ofReal_re]
  exact Finset.sum_congr rfl fun i _ => by ring

end

section
open Matrix MeasureTheory Set
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix (ι) (ι) ℂ

/-! ## Small helpers -/

omit [Fintype ι] [DecidableEq ι] in
/-- the real scalar action on matrices is the complex one -/
theorem real_smul_eq (s : ℝ) (X : Mat) : s • X = (s : ℂ) • X := by
  ext i j; simp [Complex.real_smul]

/-- `U diag(1) U* = 1` for unitary `U` -/
theorem conjDiag_one {U : Mat} (hU : U ∈ unitaryGroup (ι) ℂ) : Rqc.conjDiag U (fun _ => 1) = 1 := by
  have h : U * Uᴴ = 1 := mul_conjTranspose_self_of_mem_unitaryGroup hU
  unfold Rqc.conjDiag
  have : diagonal (fun _ : ι => (((1 : ℝ) : ℝ) : ℂ)) = 1 := by simp
  rw [this, Matrix.mul_one, h]

end

section
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix (ι) (ι) ℂ

/-! ## The eigenbasis of a Hermitian matrix -/

theorem conjDiag_mul_conjDiag_real {x : Mat} (hx : x.IsHermitian) (α β : ι → ℝ) :
    (hx.eigenvectorUnitary : Mat) * diagonal (fun i => ((α i : ℝ) : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ *
        ((hx.eigenvectorUnitary : Mat) * diagonal (fun i => ((β i : ℝ) : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ) =
      (hx.eigenvectorUnitary : Mat) * diagonal (fun i => ((α i * β i : ℝ) : ℂ)) *
        (hx.eigenvectorUnitary : Mat)ᴴ := by
  calc _ = (hx.eigenvectorUnitary : Mat) * (diagonal (fun i => ((α i : ℝ) : ℂ)) *
        ((hx.eigenvectorUnitary : Mat)ᴴ * (hx.eigenvectorUnitary : Mat)) *
          diagonal (fun i => ((β i : ℝ) : ℂ))) * (hx.eigenvectorUnitary : Mat)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [eig_unitary hx, Matrix.mul_one, diagonal_mul_diagonal]
        congr 3
        funext i
        push_cast
        rfl

theorem one_eq_conjDiag {x : Mat} (hx : x.IsHermitian) :
    (1 : Mat) = (hx.eigenvectorUnitary : Mat) * diagonal (fun _ => (1 : ℂ)) * (hx.eigenvectorUnitary : Mat)ᴴ := by
  rw [diagonal_one, Matrix.mul_one, eig_unitary' hx]

theorem one_eq_conjDiag_real {x : Mat} (hx : x.IsHermitian) :
    (1 : Mat) = (hx.eigenvectorUnitary : Mat) * diagonal (fun _ => ((1 : ℝ) : ℂ)) *
      (hx.eigenvectorUnitary : Mat)ᴴ := by
  rw [Complex.ofReal_one]
  exact one_eq_conjDiag hx

/-- `re tr X = Σᵢ λᵢ` -/
theorem re_trace_eq_sum_eigenvalues {X : Mat} (hX : X.IsHermitian) : X.trace.re = ∑ i, hX.eigenvalues i := by
  have h := trace_mul_conjDiag hX.eigenvectorUnitary.2 (lam := hX.eigenvalues) (c := fun _ => 1) (spec_eq hX)
  rw [conjDiag_one hX.eigenvectorUnitary.2, Matrix.mul_one] at h
  rw [h, Complex.ofReal_re]
  simp only [mul_one]

/-- a diagonal matrix as a combination of the diagonal matrix units -/
theorem diagonal_eq_sum_single (x : ι → ℂ) :
    diagonal x = ∑ j, x j • diagonal (Pi.single j (1 : ℂ)) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h; simp [Pi.single_apply]
  · simp [diagonal_apply_ne _ h]

/-- the rank-one projector `uⱼ uⱼᴴ` onto the `j`-th eigenvector of a Hermitian `ρ` -/
def eigProj {ρ : Mat} (hρ : ρ.IsHermitian) (j : ι) : Mat :=
  (hρ.eigenvectorUnitary : Mat) * diagonal (Pi.single j (1 : ℂ)) * (hρ.eigenvectorUnitary : Mat)ᴴ

theorem posSemidef_eigProj {ρ : Mat} (hρ : ρ.IsHermitian) (j : ι) : (eigProj hρ j).PosSemidef := by
  unfold eigProj
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem trace_eigProj {ρ : Mat} (hρ : ρ.IsHermitian) (j : ι) : (eigProj hρ j).trace = 1 := by
  unfold eigProj
  rw [trace_mul_comm, ← Matrix.mul_assoc, eig_unitary hρ, Matrix.one_mul, trace_diagonal]
  simp

theorem sum_eigProj {ρ : Mat} (hρ : ρ.IsHermitian) : ∑ j, eigProj hρ j = 1 := by
  unfold eigProj
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h := diagonal_eq_sum_single (ι := ι) (fun _ => 1)
  simp only [one_smul] at h
  rw [← h, diagonal_one, Matrix.mul_one, eig_unitary' hρ]

/-- spectral decomposition `ρ = Σⱼ λⱼ uⱼ uⱼᴴ` -/
theorem eq_sum_eigProj {ρ : Mat} (hρ : ρ.IsHermitian) :
    ρ = ∑ j, (hρ.eigenvalues j : ℂ) • eigProj hρ j := by
  refine (spec_eq hρ).trans ?_
  rw [diagonal_eq_sum_single, Finset.mul_sum, Finset.sum_mul]
  simp only [eigProj, Matrix.mul_smul, Matrix.smul_mul]

end

section
open Matrix
open scoped ComplexOrder
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

/-! ## The frame -/

/-- the frame `F = V diag(√λ)` of a PSD matrix `σ = V diag(λ) V†` -/
def frame {σ : Mat} (hσ : σ.PosSemidef) : Mat :=
  (hσ.1.eigenvectorUnitary : Mat) * diagonal (fun i => ((Real.sqrt (hσ.1.eigenvalues i) : ℝ) : ℂ))

theorem diag_sqrt_sq {σ : Mat} (hσ : σ.PosSemidef) :
    diagonal (fun i => ((Real.sqrt (hσ.1.eigenvalues i) : ℝ) : ℂ)) *
      (diagonal (fun i => ((Real.sqrt (hσ.1.eigenvalues i) : ℝ) : ℂ)))ᴴ =
      diagonal (fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ)) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_nonneg i)]

/-- `F F† = σ` -/
theorem frame_mul_conjTranspose {σ : Mat} (hσ : σ.PosSemidef) : frame hσ * (frame hσ)ᴴ = σ := by
  unfold frame
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diag_sqrt_sq hσ,
    ← Matrix.mul_assoc]
  exact (Rqc.spec_eq hσ.1).symm

/-- `Γ = F† F = diag λ` -/
theorem conjTranspose_frame_mul {σ : Mat} (hσ : σ.PosSemidef) :
    (frame hσ)ᴴ * frame hσ = diagonal (fun i => ((hσ.1.eigenvalues i : ℝ) : ℂ)) := by
  unfold frame
  have h1 : (hσ.1.eigenvectorUnitary : Mat)ᴴ * (hσ.1.eigenvectorUnitary : Mat) = 1 :=
    conjTranspose_mul_self_of_mem_unitaryGroup (hσ.1.eigenvectorUnitary).2
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (hσ.1.eigenvectorUnitary : Mat),
    h1, Matrix.one_mul, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_nonneg i)]

/-- `F Γᵏ F† = σᵏ⁺¹` for any `F` with `F F† = σ` (`Γ = F† F`) -/
theorem frame_pow {F σ : Mat} (h : F * Fᴴ = σ) (k : ℕ) : F * (Fᴴ * F) ^ k * Fᴴ = σ ^ (k + 1) := by
  induction k with
  | zero => rw [pow_zero, Matrix.mul_one, zero_add, pow_one, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc F * ((Fᴴ * F) ^ k * (Fᴴ * F)) * Fᴴ = F * (Fᴴ * F) ^ k * Fᴴ * (F * Fᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]

/-- the basic word identity `tr(Γᵃ (F†PF) Γᵇ (F†QF)) = tr(σᵃ⁺¹ P σᵇ⁺¹ Q)` -/
theorem trace_gram_word {F σ : Mat} (h : F * Fᴴ = σ) (P Q : Mat) (a b : ℕ) :
    ((Fᴴ * F) ^ a * (Fᴴ * P * F) * (Fᴴ * F) ^ b * (Fᴴ * Q * F)).trace =
      (σ ^ (a + 1) * P * σ ^ (b + 1) * Q).trace := by
  rw [← frame_pow h a, ← frame_pow h b]
  have e : (Fᴴ * F) ^ a * (Fᴴ * P * F) * (Fᴴ * F) ^ b * (Fᴴ * Q * F) =
      ((Fᴴ * F) ^ a * Fᴴ * P * F * (Fᴴ * F) ^ b * Fᴴ * Q) * F := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr(Γᵃ (F†PF)) = tr(σᵃ⁺¹ P)` -/
theorem trace_gram_mul {F σ : Mat} (h : F * Fᴴ = σ) (P : Mat) (a : ℕ) :
    ((Fᴴ * F) ^ a * (Fᴴ * P * F)).trace = (σ ^ (a + 1) * P).trace := by
  rw [← frame_pow h a]
  have e : (Fᴴ * F) ^ a * (Fᴴ * P * F) = ((Fᴴ * F) ^ a * Fᴴ * P) * F := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `tr Γⁿ = tr σⁿ` -/
theorem trace_gram_pow {F σ : Mat} (h : F * Fᴴ = σ) (n : ℕ) :
    ((Fᴴ * F) ^ n).trace = (σ ^ n).trace := by
  rw [Rqc.trace_pow_mul_comm, h]

/-- **Monitoring part in frame form**: `tr (BσB)ⁿ = tr (Γ + M)ⁿ`, `Γ = F†F`, `M = F†(B·B − 1)F`. -/
theorem trace_conj_pow_eq_gram {F σ : Mat} (h : F * Fᴴ = σ) {B : Mat} (hB : B.IsHermitian) (n : ℕ) :
    ((B * σ * B) ^ n).trace = ((Fᴴ * F + Fᴴ * (B * B - 1) * F) ^ n).trace := by
  have e1 : B * σ * B = (B * F) * (B * F)ᴴ := by
    rw [conjTranspose_mul, hB.eq, ← h]; simp only [Matrix.mul_assoc]
  have e2 : Fᴴ * F + Fᴴ * (B * B - 1) * F = (B * F)ᴴ * (B * F) := by
    rw [conjTranspose_mul, hB.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]; abel
  rw [e1, e2, Rqc.trace_pow_mul_comm]

end

end Rqc

end
