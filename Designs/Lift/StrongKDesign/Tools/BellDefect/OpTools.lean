import StrongKDesign.Tools.BellDefect.WeightedHell
import RqcLean.Entropy.Basic
import RqcLean.Entropy.NegTrace
import RqcLean.Entropy.DPI
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Operator tools: trace Jensen, operator monotonicity and concavity of the square root, a Schwarz inequality

Matrices are complex over finite index types; `√X = msqrt X = cfc Real.sqrt X`, `f(x) = x log x`.

## Main results

* (TJ) `re_trace_mul_mlog_map_le`: for a linear `Ψ` that maps positive semidefinite to positive semidefinite
  matrices with `Ψ 1 = 1`, and `A ⪰ 0`: `re tr(Ψ A log Ψ A) ≤ re tr Ψ(A log A)`; `posDef_map_of_posDef`:
  `Ψ A ≻ 0` for `A ≻ 0`.
* `msqrt_mul_msqrt_of_posSemidef`, `msqrt_posSemidef`: `√B √B = B` and `√B ⪰ 0` for `B ⪰ 0`.
* (SM) `posSemidef_msqrt_sub_of_sq_le`: `A, B ⪰ 0`, `A² ⪯ B` ⟹ `A ⪯ √B`.
* (SC) `posSemidef_msqrt_convex_sub`: `(1 − t)√A + t√B ⪯ √((1 − t)A + tB)` for `A, B ⪰ 0`, `t ∈ [0, 1]`.
* `isHermitian_map_of_posSemidef`: a positive linear map sends Hermitian matrices to Hermitian matrices.
* (KS) `posSemidef_map_sq_sub`: `(Ψ a)² ⪯ Ψ(a²)` for a positive linear `Ψ`, Hermitian `a`, `E = Ψ a` with
  `Ψ(a E) = E²`, `Ψ(E a) = E²`, `Ψ(E²) = E²`.
* (JΨ) `posSemidef_msqrt_map_sub`: `Ψ(√ρ) ⪯ √(Ψ ρ)` for `ρ ⪰ 0` under the hypotheses of (KS) for `a = √ρ`.
* `commute_msqrt`, `commute_mlog`: `Commute A X` implies `Commute A √X` and `Commute A (log X)`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

/-! ## Commutation with functions of a matrix -/

theorem commute_msqrt {A X : Mat} (h : Commute A X) : Commute A (msqrt X) :=
  (Commute.cfc_real h.symm Real.sqrt).symm

theorem commute_mlog {A X : Mat} (h : Commute A X) : Commute A (mlog X) := by
  rw [mlog_eq_cfc_log]
  exact (Commute.cfc_real h.symm Real.log).symm

/-! ## Trace Jensen for `x log x` -/

/-- `U diag(x) Uᴴ = Σⱼ xⱼ uⱼ uⱼᴴ` in the eigenbasis of a Hermitian `A`. -/
theorem conjDiag_eq_sum_eigProj {A : Mat} (hA : A.IsHermitian) (x : ι → ℝ) :
    (hA.eigenvectorUnitary : Mat) * diagonal (fun i => ((x i : ℝ) : ℂ)) * (hA.eigenvectorUnitary : Mat)ᴴ =
      ∑ j, ((x j : ℝ) : ℂ) • eigProj hA j := by
  rw [diagonal_eq_sum_single, Finset.mul_sum, Finset.sum_mul]
  simp only [eigProj, Matrix.mul_smul, Matrix.smul_mul]

/-- `A log A = Σⱼ λⱼ log λⱼ uⱼ uⱼᴴ`. -/
theorem mul_mlog_eq_sum_eigProj {A : Mat} (hA : A.IsHermitian) :
    A * mlog A = ∑ j, ((hA.eigenvalues j * Real.log (hA.eigenvalues j) : ℝ) : ℂ) • eigProj hA j := by
  have h := conjDiag_mul_conjDiag_real hA hA.eigenvalues (fun i => Real.log (hA.eigenvalues i))
  rw [← spec_eq hA, ← mlog_eq_eig hA] at h
  rw [h, conjDiag_eq_sum_eigProj]

/-- **(TJ) Trace Jensen inequality for `x log x`.** For a linear `Ψ` mapping positive semidefinite matrices to
positive semidefinite matrices with `Ψ 1 = 1`, and `A ⪰ 0`: `re tr(Ψ A log Ψ A) ≤ re tr Ψ(A log A)`. -/
theorem re_trace_mul_mlog_map_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef)
    (hunit : Ψ 1 = 1) {A : Mat} (hA : A.PosSemidef) :
    (Ψ A * mlog (Ψ A)).trace.re ≤ (Ψ (A * mlog A)).trace.re := by
  have hC : (Ψ A).IsHermitian := (hpos A hA).isHermitian
  obtain ⟨V, hV1, hV2, hVC⟩ : ∃ V : Matrix κ κ ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * Ψ A * V = diagonal (fun i => (hC.eigenvalues i : ℂ)) :=
    ⟨_, eig_unitary hC, eig_unitary' hC, eig_conj_self hC⟩
  obtain ⟨P, hPdef⟩ : ∃ P : κ → ι → ℝ, P = fun k j => ((Vᴴ * Ψ (eigProj hA.1 j) * V) k k).re :=
    ⟨_, rfl⟩
  have hP : ∀ k j, 0 ≤ P k j := fun k j => by
    have h := ((hpos _ (posSemidef_eigProj hA.1 j)).conjTranspose_mul_mul_same V).diag_nonneg (i := k)
    rw [hPdef]
    exact (Complex.nonneg_iff.mp h).1
  have hrow : ∀ k, ∑ j, P k j = 1 := fun k => by
    have e : ∑ j, P k j = ((Vᴴ * Ψ (∑ j, eigProj hA.1 j) * V) k k).re := by
      simp only [hPdef, map_sum, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, Complex.re_sum]
    rw [e, sum_eigProj, hunit, Matrix.mul_one, hV1]
    simp
  have hd : ∀ (x : ι → ℝ) k,
      ((Vᴴ * Ψ (∑ j, ((x j : ℝ) : ℂ) • eigProj hA.1 j) * V) k k).re = ∑ j, P k j * x j := fun x k => by
    simp only [hPdef, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hR : (Ψ (A * mlog A)).trace.re = ∑ k, ((Vᴴ * Ψ (A * mlog A) * V) k k).re := by
    have e : (Vᴴ * Ψ (A * mlog A) * V).trace = (Ψ (A * mlog A)).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul]
    rw [← e]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  have heig : ∀ k, hC.eigenvalues k = ((Vᴴ * Ψ A * V) k k).re := fun k => by
    rw [hVC]
    simp
  rw [re_trace_self_mul_mlog hC, hR]
  refine Finset.sum_le_sum fun k _ => ?_
  have hd1 := hd hA.1.eigenvalues k
  have hd2 := hd (fun j => hA.1.eigenvalues j * Real.log (hA.1.eigenvalues j)) k
  beta_reduce at hd2
  rw [← eq_sum_eigProj hA.1] at hd1
  rw [← mul_mlog_eq_sum_eigProj hA.1] at hd2
  rw [heig k, hd1, hd2]
  have hJ := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := P k) (p := hA.1.eigenvalues)
    (fun j _ => hP k j) (hrow k) (fun j _ => Set.mem_Ici.mpr (hA.eigenvalues_nonneg j))
  simpa only [smul_eq_mul] using hJ

/-- A unital positive linear map sends positive definite matrices to positive definite matrices. -/
theorem posDef_map_of_posDef {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ψ : Mat →ₗ[ℂ] Matrix κ κ ℂ) (hpos : ∀ X : Mat, X.PosSemidef → (Ψ X).PosSemidef)
    (hunit : Ψ 1 = 1) {A : Mat} (hA : A.PosDef) : (Ψ A).PosDef :=
  posDef_map_of_unital Ψ hpos hunit hA

/-! ## The square root -/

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
