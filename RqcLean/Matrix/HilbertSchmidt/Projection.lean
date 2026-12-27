import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Projections for the Hilbert–Schmidt pairing on matrices

The real Hilbert–Schmidt pairing `hsRe X Y = re tr(Xᴴ Y)`, and linear maps on matrices that are orthogonal projections
for the pairing `tr(Xᴴ Y)`. The isometry `vecE` onto `EuclideanSpace ℂ (ι × ι)` turns such a map into a symmetric
projection of a Hilbert space, so that Mathlib's inner product space API applies.

## Main results

* `hsRe`, `hsRe_self_nonneg`, `hsRe_self_pos`, `hsRe_symm`, `hsRe_sub_left`, `hsRe_add_right`, …: the pairing;
  `sq_hsRe_le_mul`: the Cauchy–Schwarz inequality;
* `IsHSProjection E`: `E` is idempotent and `tr((E X)ᴴ Y) = tr(Xᴴ E Y)`;
* `IsHSProjection.comp_eq_of_comp_eq`: if `E ∘ F = F` for two such projections, then `F ∘ E = F`;
* `hsRe_sub_proj`: `hsRe X (X - F X) = hsRe (X - F X) (X - F X)` for such a projection `F`;
* `hsRe_hsProjection_symm`, `hsRe_proj_self`, `hsRe_proj_nonneg`, `hsRe_proj_le`: `⟨X, E X⟩ = ‖E X‖²` lies between `0`
  and `⟨X, X⟩`; `hsRe_sandwich_eq`: `⟨X, A B A X⟩ = ‖B A X‖²` for two projections;
* `vecE`, `inner_vecE`, `re_inner_vecE`, `norm_sq_vecE`: vectorisation
  `Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι)`, under which the inner product is `⟪vecE M, vecE N⟫ = tr (Mᴴ N)`;
* `hsOp E`, `hsOp_vecE`: a linear map on matrices as an operator on that space;
* **`IsHSProjection.isSymmetricProjection_hsOp`**: a Hilbert–Schmidt projection gives a symmetric projection.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {ι : Type*} [Fintype ι]

/-! ## The pairing -/

/-- `tr(Xᴴ Y) = Σ_{(a, b)} conj(X_{ab}) Y_{ab}`. -/
theorem trace_conjTranspose_mul_eq_sum (X Y : Matrix ι ι ℂ) :
    (Xᴴ * Y).trace = ∑ p : ι × ι, star (X p.1 p.2) * Y p.1 p.2 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- The real Hilbert–Schmidt pairing `re tr(Xᴴ Y)`. -/
def hsRe (X Y : Matrix ι ι ℂ) : ℝ := (Xᴴ * Y).trace.re

theorem hsRe_self_nonneg (X : Matrix ι ι ℂ) : 0 ≤ hsRe X X :=
  (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

theorem hsRe_sub_left (X Y Z : Matrix ι ι ℂ) : hsRe (X - Y) Z = hsRe X Z - hsRe Y Z := by
  simp [hsRe, conjTranspose_sub, Matrix.sub_mul, trace_sub]

theorem hsRe_symm (X Y : Matrix ι ι ℂ) : hsRe X Y = hsRe Y X := by
  unfold hsRe
  have h : (Yᴴ * X).trace = star ((Xᴴ * Y).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

theorem hsRe_add_left (X Y Z : Matrix ι ι ℂ) : hsRe (X + Y) Z = hsRe X Z + hsRe Y Z := by
  simp [hsRe, conjTranspose_add, Matrix.add_mul, trace_add]

theorem hsRe_add_right (X Y Z : Matrix ι ι ℂ) : hsRe X (Y + Z) = hsRe X Y + hsRe X Z := by
  simp [hsRe, Matrix.mul_add, trace_add]

theorem hsRe_sub_right (X Y Z : Matrix ι ι ℂ) : hsRe X (Y - Z) = hsRe X Y - hsRe X Z := by
  simp [hsRe, Matrix.mul_sub, trace_sub]

theorem hsRe_smul_left (c : ℝ) (X Y : Matrix ι ι ℂ) : hsRe ((c : ℂ) • X) Y = c * hsRe X Y := by
  simp [hsRe, conjTranspose_smul, Matrix.smul_mul, trace_smul]

theorem hsRe_smul_right (c : ℝ) (X Y : Matrix ι ι ℂ) : hsRe X ((c : ℂ) • Y) = c * hsRe X Y := by
  simp [hsRe, Matrix.mul_smul, trace_smul]

/-! ## Projections -/

/-- A linear map on matrices that is an orthogonal projection for the Hilbert–Schmidt pairing: idempotent and
self-adjoint. -/
structure IsHSProjection {n : Type*} [Fintype n] (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  /-- `E` is idempotent -/
  idem : ∀ X, E (E X) = E X
  /-- `E` is self-adjoint for `tr(Xᴴ Y)` -/
  trace_symm : ∀ X Y, ((E X)ᴴ * Y).trace = (Xᴴ * E Y).trace

/-- If `E` fixes the range of `F`, then also `F ∘ E = F`: take adjoints. -/
theorem IsHSProjection.comp_eq_of_comp_eq {E F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E)
    (hF : IsHSProjection F) (h : ∀ X, E (F X) = F X) (X : Matrix ι ι ℂ) : F (E X) = F X := by
  classical
  rw [Matrix.ext_iff_trace_mul_left]
  intro Y
  obtain ⟨Z, rfl⟩ : ∃ Z : Matrix ι ι ℂ, Zᴴ = Y := ⟨Yᴴ, conjTranspose_conjTranspose Y⟩
  rw [← hF.trace_symm, ← hF.trace_symm, ← hE.trace_symm, h]

/-- `re tr (Xᴴ (X − F X)) = re tr ((X − F X)ᴴ (X − F X))` for an orthogonal projection `F`. -/
theorem hsRe_sub_proj {F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hF : IsHSProjection F)
    (X : Matrix ι ι ℂ) : hsRe X (X - F X) = hsRe (X - F X) (X - F X) := by
  have h : hsRe (F X) (X - F X) = 0 := by
    rw [hsRe, hF.trace_symm, map_sub, hF.idem, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  rw [hsRe_sub_left X (F X), h, sub_zero]

/-- A Hilbert–Schmidt projection is symmetric for the real pairing. -/
theorem hsRe_hsProjection_symm {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) (X Y : Matrix ι ι ℂ) :
    hsRe (E X) Y = hsRe X (E Y) := congrArg Complex.re (hE.trace_symm X Y)

/-- `‖E X‖² = ⟨X, E X⟩` for an orthogonal projection `E`. -/
theorem hsRe_proj_self {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) (X : Matrix ι ι ℂ) :
    hsRe (E X) (E X) = hsRe X (E X) := by
  rw [hsRe_hsProjection_symm hE, hE.idem]

/-- `⟨X, E X⟩ ≥ 0` for an orthogonal projection `E`. -/
theorem hsRe_proj_nonneg {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) (X : Matrix ι ι ℂ) :
    0 ≤ hsRe X (E X) := (hsRe_self_nonneg _).trans_eq (hsRe_proj_self hE X)

/-- An orthogonal projection does not increase `⟨X, X⟩`. -/
theorem hsRe_proj_le {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) (X : Matrix ι ι ℂ) :
    hsRe X (E X) ≤ hsRe X X := by
  have h := hsRe_sub_proj hE X
  rw [hsRe_sub_right X X (E X)] at h
  linarith only [h, hsRe_self_nonneg (X - E X)]

/-- `⟨X, A B A X⟩ = ‖B A X‖²` for projections `A` and `B`. -/
theorem hsRe_sandwich_eq {A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hA : IsHSProjection A) (hB : IsHSProjection B)
    (X : Matrix ι ι ℂ) : hsRe X (A (B (A X))) = hsRe (B (A X)) (B (A X)) := by
  rw [hsRe_proj_self hB, hsRe_hsProjection_symm hA X]

/-! ## Matrices as vectors of a Hilbert space -/

omit [Fintype ι] in
/-- vectorisation of a square matrix into `EuclideanSpace ℂ (ι × ι)` -/
def vecE : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun M := WithLp.toLp 2 (fun p => M p.1 p.2)
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] in
@[simp] theorem vecE_apply (M : Matrix ι ι ℂ) (p : ι × ι) : (vecE M).ofLp p = M p.1 p.2 := rfl

/-- the Hilbert–Schmidt inner product on `EuclideanSpace ℂ (ι × ι)` is `tr (Mᴴ N)` -/
theorem inner_vecE (M N : Matrix ι ι ℂ) : inner ℂ (vecE M) (vecE N) = (Mᴴ * N).trace := by
  rw [trace_conjTranspose_mul_eq_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem re_inner_vecE (X Y : Matrix ι ι ℂ) : (inner ℂ (vecE X) (vecE Y)).re = hsRe X Y := by
  rw [inner_vecE, hsRe]

theorem norm_sq_vecE (X : Matrix ι ι ℂ) : ‖vecE X‖ ^ 2 = hsRe X X := by
  rw [← re_inner_vecE]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The Cauchy–Schwarz inequality for the real pairing. -/
theorem sq_hsRe_le_mul (X Y : Matrix ι ι ℂ) : hsRe X Y ^ 2 ≤ hsRe X X * hsRe Y Y := by
  rw [← re_inner_vecE X Y, ← norm_sq_vecE X, ← norm_sq_vecE Y, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) 2

/-- `re tr (Aᴴ A) > 0` for `A ≠ 0`. -/
theorem hsRe_self_pos {A : Matrix ι ι ℂ} (hA : A ≠ 0) : 0 < hsRe A A := by
  rw [← norm_sq_vecE]
  have h : vecE A ≠ 0 := fun h => hA (vecE.map_eq_zero_iff.1 h)
  positivity

/-- A linear map on matrices as an operator on `EuclideanSpace ℂ (ι × ι)`. -/
def hsOp (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  vecE.toLinearMap ∘ₗ E ∘ₗ vecE.symm.toLinearMap

omit [Fintype ι] in
theorem hsOp_vecE (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    hsOp E (vecE X) = vecE (E X) := by
  simp [hsOp]

/-- A Hilbert–Schmidt projection on matrices is a symmetric projection of `EuclideanSpace ℂ (ι × ι)`. -/
theorem IsHSProjection.isSymmetricProjection_hsOp {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hE : IsHSProjection E) :
    (hsOp E).IsSymmetricProjection := by
  refine ⟨LinearMap.ext fun x => ?_, fun x y => ?_⟩
  · obtain ⟨X, rfl⟩ := vecE.surjective x
    rw [Module.End.mul_apply, hsOp_vecE, hsOp_vecE, hE.idem]
  · obtain ⟨X, rfl⟩ := vecE.surjective x
    obtain ⟨Y, rfl⟩ := vecE.surjective y
    rw [hsOp_vecE, hsOp_vecE, inner_vecE, inner_vecE, hE.trace_symm]

theorem re_inner_vecE_sub_hsOp (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    (inner ℂ (vecE X) (vecE X - hsOp E (vecE X))).re = hsRe X (X - E X) := by
  rw [hsOp_vecE, ← map_sub, re_inner_vecE]

end Rqc

end
