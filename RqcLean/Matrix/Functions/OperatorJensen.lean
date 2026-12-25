import RqcLean.Matrix.Functions.SquareRoot
import RqcLean.Matrix.Functions.NegativePart

/-!
# Operator monotonicity and concavity of the square root, and a Schwarz inequality

Matrices are complex over finite index types; `√X = msqrt X` (`RqcLean/Matrix/Functions/SquareRoot.lean`).

## Main results

* (SM) `posSemidef_msqrt_sub_of_sq_le`: `A, B ⪰ 0`, `A² ⪯ B` ⟹ `A ⪯ √B`.
* (SC) `posSemidef_msqrt_convex_sub`: `(1 − t)√A + t√B ⪯ √((1 − t)A + tB)` for `A, B ⪰ 0`, `t ∈ [0, 1]`.
* `isHermitian_map_of_posSemidef`: a positive linear map sends Hermitian matrices to Hermitian matrices.
* (KS) `posSemidef_map_sq_sub`: `(Ψ a)² ⪯ Ψ(a²)` for a positive linear `Ψ`, Hermitian `a`, `E = Ψ a` with
  `Ψ(a E) = E²`, `Ψ(E a) = E²`, `Ψ(E²) = E²`.
* (JΨ) `posSemidef_msqrt_map_sub`: `Ψ(√ρ) ⪯ √(Ψ ρ)` for `ρ ⪰ 0` under the hypotheses of (KS) for `a = √ρ`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Monotonicity and concavity of the square root -/

section Sqrt
open scoped Matrix.Norms.L2Operator MatrixOrder

/-- **(SM) Operator monotonicity of the square root**: `A, B ⪰ 0` and `A² ⪯ B` give `A ⪯ √B`. -/
theorem posSemidef_msqrt_sub_of_sq_le {A B : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (B - A * A).PosSemidef) : (msqrt B - A).PosSemidef := by
  rw [msqrt_eq_cfc_sqrt hB, ← Matrix.le_iff]
  have h2 := CFC.sqrt_le_sqrt (A * A) B (Matrix.le_iff.mpr h)
  rwa [CFC.sqrt_mul_self A (Matrix.nonneg_iff_posSemidef.mpr hA)] at h2

end Sqrt

/-- **(SC) Operator concavity of the square root**: `(1 − t)√A + t√B ⪯ √((1 − t)A + tB)` for `A, B ⪰ 0`,
`t ∈ [0, 1]`. -/
theorem posSemidef_msqrt_convex_sub {A B : Mat} (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    (msqrt ((1 - t) • A + t • B) - ((1 - t) • msqrt A + t • msqrt B)).PosSemidef := by
  have ha := msqrt_posSemidef hA
  have hb := msqrt_posSemidef hB
  have hT : ((1 - t) • msqrt A + t • msqrt B).PosSemidef :=
    (ha.smul (by linarith)).add (hb.smul h0)
  have hAB : ((1 - t) • A + t • B).PosSemidef := (hA.smul (by linarith)).add (hB.smul h0)
  refine posSemidef_msqrt_sub_of_sq_le hT hAB ?_
  have hab : (msqrt A - msqrt B)ᴴ = msqrt A - msqrt B := by
    rw [conjTranspose_sub, msqrt_conjTranspose, msqrt_conjTranspose]
  have e : ∀ a b : Mat, (1 - t) • (a * a) + t • (b * b) - ((1 - t) • a + t • b) * ((1 - t) • a + t • b) =
      (t * (1 - t)) • ((a - b) * (a - b)) := by
    intro a b
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    module
  have e' := e (msqrt A) (msqrt B)
  rw [msqrt_mul_msqrt_of_posSemidef hA, msqrt_mul_msqrt_of_posSemidef hB] at e'
  rw [e']
  have hsq := posSemidef_conjTranspose_mul_self (msqrt A - msqrt B)
  rw [hab] at hsq
  exact hsq.smul (mul_nonneg h0 (by linarith))

/-! ## A Schwarz inequality for bimodule-type maps -/

/-- A positive linear map sends Hermitian matrices to Hermitian matrices. -/
theorem isHermitian_map_of_posSemidef {κ : Type*} [Fintype κ] (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ)
    (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef) {a : Mat} (ha : a.IsHermitian) :
    (Ψ a).IsHermitian := by
  have e := congrArg Ψ (matPosPart_sub_matNegPart ha)
  rw [map_sub] at e
  rw [← e]
  exact (hpos _ (posSemidef_matPosPart ha)).isHermitian.sub (hpos _ (posSemidef_matNegPart ha)).isHermitian

/-- **(KS)** For a positive linear `Ψ`, a Hermitian `a` and `E = Ψ a` with `Ψ(a E) = E²`, `Ψ(E a) = E²`,
`Ψ(E²) = E²`: `Ψ(a²) − E² = Ψ((a − E)²) ⪰ 0`. -/
theorem posSemidef_map_sq_sub (Ψ : Mat →ₗ[ℂ] Mat) (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef)
    {a : Mat} (ha : a.IsHermitian) (h1 : Ψ (a * Ψ a) = Ψ a * Ψ a) (h2 : Ψ (Ψ a * a) = Ψ a * Ψ a)
    (h3 : Ψ (Ψ a * Ψ a) = Ψ a * Ψ a) : (Ψ (a * a) - Ψ a * Ψ a).PosSemidef := by
  have hE : (Ψ a).IsHermitian := isHermitian_map_of_posSemidef Ψ hpos ha
  have hd : (a - Ψ a)ᴴ = a - Ψ a := by rw [conjTranspose_sub, ha.eq, hE.eq]
  have e : Ψ ((a - Ψ a)ᴴ * (a - Ψ a)) = Ψ (a * a) - Ψ a * Ψ a := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, map_sub, map_sub, map_sub, h1, h2, h3]
    abel
  rw [← e]
  exact hpos _ (posSemidef_conjTranspose_mul_self _)

/-- **(JΨ)** `Ψ(√ρ) ⪯ √(Ψ ρ)` for `ρ ⪰ 0` and a positive linear `Ψ` satisfying the hypotheses of (KS) for
`a = √ρ`. -/
theorem posSemidef_msqrt_map_sub (Ψ : Mat →ₗ[ℂ] Mat) (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef)
    {ρ : Mat} (hρ : ρ.PosSemidef) (h1 : Ψ (msqrt ρ * Ψ (msqrt ρ)) = Ψ (msqrt ρ) * Ψ (msqrt ρ))
    (h2 : Ψ (Ψ (msqrt ρ) * msqrt ρ) = Ψ (msqrt ρ) * Ψ (msqrt ρ))
    (h3 : Ψ (Ψ (msqrt ρ) * Ψ (msqrt ρ)) = Ψ (msqrt ρ) * Ψ (msqrt ρ)) :
    (msqrt (Ψ ρ) - Ψ (msqrt ρ)).PosSemidef := by
  have ha := msqrt_posSemidef hρ
  have hKS := posSemidef_map_sq_sub Ψ hpos ha.isHermitian h1 h2 h3
  rw [msqrt_mul_msqrt_of_posSemidef hρ] at hKS
  exact posSemidef_msqrt_sub_of_sq_le (hpos _ ha) (hpos _ hρ) hKS

end Rqc
