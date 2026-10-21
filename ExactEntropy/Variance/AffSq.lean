import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import RqcLean.Matrix.Frobenius
import RqcLean.Matrix.AffSq
import RqcLean.Matrix.Frame
import RqcLean.Matrix.Loewner

/-!
# The affine-invariant quadratic form `affSq X E = re tr(X⁻¹ E X⁻¹ E)`

Matrix-algebraic only.  Every estimate goes through the diagonal formula
`affSq X E = Σᵢⱼ |Fᵢⱼ|² /(xᵢ xⱼ)` for `X = V diag(x) Vᴴ`, `F = Vᴴ E V`.
The Hilbert–Schmidt norm is `Rqc.frobSq` (`hs = √frobSq`).
-/

/-! **W3**: The affine-invariant form `affSq` and its estimates moved to `RqcLean.Matrix.AffSq` (W3); what remains here is the walk step bound. -/

open Rqc
open Matrix
open scoped ComplexOrder

namespace Variance

variable {d : ℕ}

local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem star_mem {V : 𝕄} (hV : V ∈ unitaryGroup (Fin d) ℂ) : star V ∈ unitaryGroup (Fin d) ℂ :=
  Unitary.star_mem hV

/-- Tier-2 step bound: `A = 1 + C`, `−ε ⪯ C ⪯ ε`, `R` unitary:
`affSq A (R A Rᴴ − A) ≤ (2 ε hs(R − 1)/(1−ε))²`. -/
theorem affSq_step {C R : 𝕄} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : 𝕄) - C).PosSemidef) (hlo : (ε • (1 : 𝕄) + C).PosSemidef)
    (hR : R ∈ unitaryGroup (Fin d) ℂ) :
    affSq (1 + C) (R * (1 + C) * Rᴴ - (1 + C)) ≤ (2 * ε * hs (R - 1) / (1 - ε)) ^ 2 := by
  have hR1 : R * star R = 1 := mem_unitaryGroup_iff.mp hR
  have hA : (1 + C)ᴴ = 1 + C := by rw [conjTranspose_add, conjTranspose_one, hC]
  have hE : (R * (1 + C) * Rᴴ - (1 + C))ᴴ = R * (1 + C) * Rᴴ - (1 + C) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA]
    simp [Matrix.mul_assoc]
  have h1ε : 0 < 1 - ε := by linarith
  have hge : ((1 + C) - (1 - ε) • (1 : 𝕄)).PosSemidef := by
    have : (1 + C) - (1 - ε) • (1 : 𝕄) = ε • (1 : 𝕄) + C := by
      rw [sub_smul, one_smul]; abel
    rw [this]; exact hlo
  have hA' : (1 + C).IsHermitian := hA
  have h := affSq_le_of_ge hA' h1ε hge hE
  -- diagonalise C
  have hEeq : R * (1 + C) * Rᴴ - (1 + C) = ((R - 1) * C - C * (R - 1)) * star R := by
    have : Rᴴ = star R := rfl
    rw [this]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc, hR1]
    abel
  have hfE : Rqc.frobSq (R * (1 + C) * Rᴴ - (1 + C)) ≤ (2 * ε) ^ 2 * Rqc.frobSq (R - 1) := by
    rw [hEeq, frobSq_mul_right (star_mem hR)]
    have hCe := spec_eq (show C.IsHermitian from hC)
    have hVu := (Matrix.IsHermitian.eigenvectorUnitary (show C.IsHermitian from hC)).2
    have hγ : ∀ i, |Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC) i| ≤ ε := by
      intro i
      have hd := diag_le_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
        ε (by rw [← hCe]; exact hup) i
      have hd2 := diag_ge_of_psd hVu (Matrix.IsHermitian.eigenvalues (show C.IsHermitian from hC))
        (-ε) (by
          rw [← hCe]
          have : C - (-ε) • (1 : 𝕄) = ε • (1 : 𝕄) + C := by rw [neg_smul, sub_neg_eq_add, add_comm]
          rw [this]; exact hlo) i
      exact abs_le.mpr ⟨hd2, hd⟩
    have := frobSq_comm_le hVu hγ (R - 1)
    rw [← hCe] at this
    exact this
  calc affSq (1 + C) _ ≤ ((1 - ε)⁻¹) ^ 2 * Rqc.frobSq _ := h
    _ ≤ ((1 - ε)⁻¹) ^ 2 * ((2 * ε) ^ 2 * Rqc.frobSq (R - 1)) :=
        mul_le_mul_of_nonneg_left hfE (sq_nonneg _)
    _ = (2 * ε * hs (R - 1) / (1 - ε)) ^ 2 := by
        rw [div_pow, mul_pow (2 * ε), hs_sq]; field_simp

/-- `hs(uᴴ v − 1) = hs(v − u)`, and the step bound in `u, v` form. -/
theorem hs_conj_sub {u v : 𝕄} (hu : u ∈ unitaryGroup (Fin d) ℂ) :
    hs (uᴴ * v - 1) = hs (u - v) := by
  have h1 : star u * u = 1 := mem_unitaryGroup_iff'.mp hu
  have : uᴴ * v - 1 = star u * (v - u) := by
    rw [Matrix.mul_sub, h1]; rfl
  rw [this, hs, frobSq_mul_left (star_mem hu), hs_sub_comm]; rfl

theorem affSq_step_uv {C u v : 𝕄} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hC : Cᴴ = C)
    (hup : (ε • (1 : 𝕄) - C).PosSemidef) (hlo : (ε • (1 : 𝕄) + C).PosSemidef)
    (hu : u ∈ unitaryGroup (Fin d) ℂ) (hv : v ∈ unitaryGroup (Fin d) ℂ) :
    affSq (1 + C) ((uᴴ * v) * (1 + C) * (uᴴ * v)ᴴ - (1 + C)) ≤
      (2 * ε * hs (u - v) / (1 - ε)) ^ 2 := by
  have := affSq_step hε0 hε1 hC hup hlo (mul_mem (star_mem hu) hv)
  simp only [Matrix.star_eq_conjTranspose] at this
  rwa [hs_conj_sub hu] at this

end Variance

#print axioms Variance.affSq_step
#print axioms Variance.affSq_step_uv
