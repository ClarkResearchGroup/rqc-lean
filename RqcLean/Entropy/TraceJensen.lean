import RqcLean.Entropy.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The trace Jensen inequality for `x log x`

Matrices are complex over finite index types.

## Main results

* `re_trace_mul_mlog_map_le`: for a linear `Ψ` that maps positive semidefinite to positive semidefinite matrices with
  `Ψ 1 = 1`, and `A ⪰ 0`: `re tr(Ψ A log Ψ A) ≤ re tr Ψ(A log A)`.
* `mul_mlog_eq_sum_eigProj`: `A log A` as a sum over the eigenprojections of `A`.
* `commute_mlog`: `Commute A X` implies `Commute A (log X)`.
-/

noncomputable section

namespace Rqc

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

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

end Rqc
