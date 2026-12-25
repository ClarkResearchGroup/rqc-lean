import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Basic

/-!
# The Moore–Penrose pseudo-inverse of a complex square matrix

`W` is a Moore–Penrose pseudo-inverse of `A` when the four Penrose equations hold:
`A W A = A`, `W A W = W`, `(A W)ᴴ = A W`, `(W A)ᴴ = W A` (`IsPenroseInverse A W`). For the Gram matrix of the
permutation operators, singular when `d < k`, this is the Weingarten matrix in all degrees.

## Main results

* `IsPenroseInverse`: the four Penrose equations;
* `penrose_unique`: a pseudo-inverse is unique;
* `penrose_conj_diagonal`: for `U` with `Uᴴ U = 1` and `D` diagonal, `U D⁺ Uᴴ` is a pseudo-inverse of `U D Uᴴ`,
  where `D⁺` inverts the diagonal entries (with `0⁻¹ = 0`);
* `penrose_exists_of_isHermitian`: a Hermitian matrix has a pseudo-inverse (spectral theorem);
* `exists_hermitian_penrose_of_isHermitian`: a Hermitian matrix has a Hermitian pseudo-inverse that commutes with it;
* `isPenroseInverse_inv`, `isPenroseInverse_iff_of_isUnit`: for invertible `A` the pseudo-inverse is `A⁻¹`.
-/

open Matrix

namespace Rqc

/-- `W` is a Moore–Penrose pseudo-inverse of `A`: the four Penrose equations. -/
def IsPenroseInverse {n : Type*} [Fintype n] (A W : Matrix n n ℂ) : Prop :=
  A * W * A = A ∧ W * A * W = W ∧ (A * W)ᴴ = A * W ∧ (W * A)ᴴ = W * A

/-- The Moore–Penrose pseudo-inverse is unique: two matrices satisfying the four Penrose equations
for `A` are equal. -/
theorem penrose_unique {n : Type*} [Fintype n] [DecidableEq n] (A W₁ W₂ : Matrix n n ℂ)
    (h₁ : A * W₁ * A = A ∧ W₁ * A * W₁ = W₁ ∧ (A * W₁)ᴴ = A * W₁ ∧ (W₁ * A)ᴴ = W₁ * A)
    (h₂ : A * W₂ * A = A ∧ W₂ * A * W₂ = W₂ ∧ (A * W₂)ᴴ = A * W₂ ∧ (W₂ * A)ᴴ = W₂ * A) :
    W₁ = W₂ := by
  obtain ⟨a1, b1, c1, d1⟩ := h₁
  obtain ⟨a2, b2, c2, d2⟩ := h₂
  have e1 : A * W₁ = A * W₂ := by
    calc A * W₁ = (A * W₂ * A) * W₁ := by rw [a2]
      _ = (A * W₂) * (A * W₁) := by simp only [Matrix.mul_assoc]
      _ = ((A * W₁) * (A * W₂))ᴴ := by
          rw [Matrix.conjTranspose_mul, c1, c2]
      _ = (A * W₂)ᴴ := by
          congr 1
          calc (A * W₁) * (A * W₂) = (A * W₁ * A) * W₂ := by simp only [Matrix.mul_assoc]
            _ = A * W₂ := by rw [a1]
      _ = A * W₂ := c2
  have e2 : W₁ * A = W₂ * A := by
    calc W₁ * A = W₁ * (A * W₂ * A) := by rw [a2]
      _ = (W₁ * A) * (W₂ * A) := by simp only [Matrix.mul_assoc]
      _ = ((W₂ * A) * (W₁ * A))ᴴ := by
          rw [Matrix.conjTranspose_mul, d1, d2]
      _ = (W₂ * A)ᴴ := by
          congr 1
          calc (W₂ * A) * (W₁ * A) = W₂ * (A * W₁ * A) := by simp only [Matrix.mul_assoc]
            _ = W₂ * A := by rw [a1]
      _ = W₂ * A := d2
  calc W₁ = W₁ * A * W₁ := b1.symm
    _ = W₁ * (A * W₁) := by rw [Matrix.mul_assoc]
    _ = W₁ * (A * W₂) := by rw [e1]
    _ = (W₁ * A) * W₂ := by rw [Matrix.mul_assoc]
    _ = (W₂ * A) * W₂ := by rw [e2]
    _ = W₂ := b2

/-- Penrose equations for a matrix `U D U*` with `U` unitary and `D` diagonal, and the
pseudo-inverse `U D⁺ U*`, where `D⁺` inverts the diagonal entries (with `0⁻¹ = 0`). -/
theorem penrose_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (d : n → ℂ) :
    (U * diagonal d * Uᴴ) * (U * diagonal (fun i => (d i)⁻¹) * Uᴴ) *
        (U * diagonal d * Uᴴ) = U * diagonal d * Uᴴ ∧
      (U * diagonal (fun i => (d i)⁻¹) * Uᴴ) * (U * diagonal d * Uᴴ) *
        (U * diagonal (fun i => (d i)⁻¹) * Uᴴ) = U * diagonal (fun i => (d i)⁻¹) * Uᴴ ∧
      ((U * diagonal d * Uᴴ) * (U * diagonal (fun i => (d i)⁻¹) * Uᴴ))ᴴ =
        (U * diagonal d * Uᴴ) * (U * diagonal (fun i => (d i)⁻¹) * Uᴴ) ∧
      ((U * diagonal (fun i => (d i)⁻¹) * Uᴴ) * (U * diagonal d * Uᴴ))ᴴ =
        (U * diagonal (fun i => (d i)⁻¹) * Uᴴ) * (U * diagonal d * Uᴴ) := by
  have key : ∀ D E : n → ℂ, (U * diagonal D * Uᴴ) * (U * diagonal E * Uᴴ) =
      U * diagonal (fun i => D i * E i) * Uᴴ := by
    intro D E
    calc (U * diagonal D * Uᴴ) * (U * diagonal E * Uᴴ)
        = U * diagonal D * (Uᴴ * U) * diagonal E * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => D i * E i) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  have herm : ∀ P : n → ℂ, (∀ i, star (P i) = P i) →
      (U * diagonal P * Uᴴ)ᴴ = U * diagonal P * Uᴴ := by
    intro P hP
    have hPd : (diagonal P)ᴴ = diagonal P := by
      rw [diagonal_conjTranspose]; congr 1; funext i; exact hP i
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPd]
    simp [Matrix.mul_assoc]
  have h1 : ∀ c : ℂ, c * c⁻¹ * c = c := by
    intro c; by_cases h : c = 0 <;> simp [h]
  have h2 : ∀ c : ℂ, c⁻¹ * c * c⁻¹ = c⁻¹ := by
    intro c; by_cases h : c = 0 <;> simp [h]
  have h3 : ∀ c : ℂ, star (c * c⁻¹) = c * c⁻¹ := by
    intro c; by_cases h : c = 0 <;> simp [h]
  have h4 : ∀ c : ℂ, star (c⁻¹ * c) = c⁻¹ * c := by
    intro c; by_cases h : c = 0 <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, key]; congr 3; funext i; exact h1 (d i)
  · rw [key, key]; congr 3; funext i; exact h2 (d i)
  · rw [key]; exact herm _ fun i => h3 (d i)
  · rw [key]; exact herm _ fun i => h4 (d i)

/-- A Hermitian matrix has a Moore–Penrose pseudo-inverse (spectral theorem: invert the nonzero
eigenvalues). -/
theorem penrose_exists_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    ∃ W, A * W * A = A ∧ W * A * W = W ∧ (A * W)ᴴ = A * W ∧ (W * A)ᴴ = W * A := by
  have hU : (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) =
      1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAeq : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Function.comp_def]
    rfl
  generalize (hA.eigenvectorUnitary : Matrix n n ℂ) = U at hU hAeq
  generalize (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) = d at hAeq
  subst hAeq
  exact ⟨_, penrose_conj_diagonal U hU d⟩

/-- An invertible matrix has its inverse as pseudo-inverse. -/
theorem isPenroseInverse_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : IsUnit A) :
    IsPenroseInverse A A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, Matrix.one_mul]
  · rw [h2, Matrix.one_mul]
  · rw [h1, Matrix.conjTranspose_one]
  · rw [h2, Matrix.conjTranspose_one]

/-- For invertible `A` the pseudo-inverse is the inverse. -/
theorem isPenroseInverse_iff_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (h : IsUnit A) (W : Matrix n n ℂ) : IsPenroseInverse A W ↔ W = A⁻¹ :=
  ⟨fun hW => penrose_unique A W _ hW (isPenroseInverse_inv h), fun hW => hW ▸ isPenroseInverse_inv h⟩

section Hermitian

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A Hermitian matrix has a Hermitian Moore–Penrose pseudo-inverse, which commutes with it. -/
theorem exists_hermitian_penrose_of_isHermitian {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ W : Matrix m m ℂ, Wᴴ = W ∧ A * W * A = A ∧ W * A * W = W ∧ A * W = W * A := by
  obtain ⟨W, h1, h2, h3, h4⟩ := penrose_exists_of_isHermitian hA
  have hAh : Aᴴ = A := hA
  have hWh : Wᴴ = W := by
    refine penrose_unique A Wᴴ W ⟨?_, ?_, ?_, ?_⟩ ⟨h1, h2, h3, h4⟩
    · have := congrArg conjTranspose h1
      simpa only [conjTranspose_mul, hAh, Matrix.mul_assoc] using this
    · have := congrArg conjTranspose h2
      simpa only [conjTranspose_mul, hAh, Matrix.mul_assoc] using this
    · have h4' := h4
      rw [conjTranspose_mul, hAh] at h4'
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hAh]
      exact h4'.symm
    · have h3' := h3
      rw [conjTranspose_mul, hAh] at h3'
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hAh]
      exact h3'.symm
  refine ⟨W, hWh, h1, h2, ?_⟩
  have h3' := h3
  rw [conjTranspose_mul, hWh, hAh] at h3'
  exact h3'.symm

end Hermitian

end Rqc
