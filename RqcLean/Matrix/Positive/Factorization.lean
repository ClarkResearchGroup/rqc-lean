import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import RqcLean.Matrix.Positive.PseudoInverse

/-!
# Square roots and factorizations of positive semidefinite matrices

## Main results

* `exists_eq_conjTranspose_mul_self_of_posSemidef`: a positive semidefinite matrix is `yᴴ y`;
* `exists_hermitian_sqrt`: a positive semidefinite `H` has a Hermitian square root that commutes with the commutant of `H`;
* `exists_hermitian_penrose_of_isHermitian`: a Hermitian matrix has a Hermitian pseudo-inverse that commutes with it;
* `exists_contraction_mul_eq`: if `Aᴴ A = Bᴴ B`, then `A = W B` with `Wᴴ W ⪯ 1`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {m : Type*} [Fintype m] [DecidableEq m]

section Factor

open scoped MatrixOrder

/-- A positive semidefinite matrix is `yᴴ y`. -/
theorem exists_eq_conjTranspose_mul_self_of_posSemidef {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    ∃ y : Matrix m m ℂ, A = yᴴ * y := by
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hA)
  exact ⟨y, hy⟩

end Factor

/-- `cfc Real.sqrt H` is a Hermitian square root of `H ⪰ 0`, and it commutes with every matrix commuting with `H`. -/
theorem exists_hermitian_sqrt {H : Matrix m m ℂ} (hH : H.PosSemidef) :
    ∃ G : Matrix m m ℂ, Gᴴ = G ∧ G * G = H ∧ ∀ Y : Matrix m m ℂ, Commute H Y → Commute G Y := by
  have hHsa : IsSelfAdjoint H := hH.isHermitian
  refine ⟨cfc Real.sqrt H, (cfc_predicate Real.sqrt H : IsSelfAdjoint (cfc Real.sqrt H)).star_eq, ?_,
    fun Y hY => hY.cfc_real Real.sqrt⟩
  calc cfc Real.sqrt H * cfc Real.sqrt H = cfc (fun x => Real.sqrt x * Real.sqrt x) H :=
        (cfc_mul Real.sqrt Real.sqrt H).symm
    _ = cfc (id : ℝ → ℝ) H := by
        refine cfc_congr fun x hx => ?_
        rw [hH.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)
    _ = H := cfc_id ℝ H hHsa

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

section Contraction

variable {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] [DecidableEq q]

/-- **Factorization through a contraction.** If `Aᴴ A = Bᴴ B`, then `A = W B` for a contraction `W`
(`Wᴴ W ⪯ 1`). With `X` the Hermitian pseudo-inverse of `H = Bᴴ B`, `W = A X Bᴴ`. -/
theorem exists_contraction_mul_eq {A : Matrix p n ℂ} {B : Matrix q n ℂ} (h : Aᴴ * A = Bᴴ * B) :
    ∃ W : Matrix p q ℂ, A = W * B ∧ (1 - Wᴴ * W).PosSemidef := by
  have hHh : (Bᴴ * B).IsHermitian := (posSemidef_conjTranspose_mul_self B).isHermitian
  have hH' : (Bᴴ * B)ᴴ = Bᴴ * B := hHh
  obtain ⟨X, hX, h1, h2, -⟩ := exists_hermitian_penrose_of_isHermitian hHh
  -- `(1 - H X) H = 0`
  have hz0 : (1 - Bᴴ * B * X) * (Bᴴ * B) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_self]
  have hz : A * (1 - X * (Bᴴ * B)) = 0 := by
    rw [← conjTranspose_mul_self_eq_zero]
    have e : (A * (1 - X * (Bᴴ * B)))ᴴ * (A * (1 - X * (Bᴴ * B))) =
        (1 - Bᴴ * B * X) * (Aᴴ * A) * (1 - X * (Bᴴ * B)) := by
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hX, hH']
      simp only [Matrix.mul_assoc]
    rw [e, h, hz0, Matrix.zero_mul]
  refine ⟨A * X * Bᴴ, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
    rw [Matrix.mul_assoc (A * X), Matrix.mul_assoc A X, ← hz]
  · have hWW : (A * X * Bᴴ)ᴴ * (A * X * Bᴴ) = B * X * Bᴴ := by
      have e : (A * X * Bᴴ)ᴴ * (A * X * Bᴴ) = B * (X * (Aᴴ * A) * X) * Bᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX]
        simp only [Matrix.mul_assoc]
      rw [e, h, h2]
    have hP : (B * X * Bᴴ) * (B * X * Bᴴ) = B * X * Bᴴ := by
      calc (B * X * Bᴴ) * (B * X * Bᴴ) = B * (X * (Bᴴ * B) * X) * Bᴴ := by simp only [Matrix.mul_assoc]
        _ = B * X * Bᴴ := by rw [h2]
    have hPh : (B * X * Bᴴ)ᴴ = B * X * Bᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]
    have e : (1 - B * X * Bᴴ)ᴴ * (1 - B * X * Bᴴ) = 1 - B * X * Bᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP, sub_self, sub_zero]
    rw [hWW, ← e]
    exact posSemidef_conjTranspose_mul_self _

end Contraction

end Rqc
