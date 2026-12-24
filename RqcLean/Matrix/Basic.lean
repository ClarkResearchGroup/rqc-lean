import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Order
import RqcLean.Matrix.Adjoint

/-!
# Basic facts on traces, vector norms and Gram matrices of complex matrices

* `Rqc.mul_pow_succ_eq`, `Rqc.trace_pow_mul_comm`: `(PQ)^{n+1} = P (QP)^n Q` and `tr (PQ)ⁿ = tr (QP)ⁿ`;
* `Rqc.trace_mul_herm_real`, `Rqc.trace_mul_eq_ofReal`: the trace of a product of two Hermitian matrices is
  real (the two orientations of the same fact); `Rqc.trace_eq_ofReal`: the trace of a Hermitian matrix is real;
* `Rqc.re_trace_mul_nonneg`: `0 ≤ re tr (P Q)` for positive semidefinite `P, Q`;
* `Rqc.trace_conj_of_isometry`, `Rqc.conj_mul_conj_of_isometry`: conjugation by an isometry `Vᴴ V = 1`;
* squared Euclidean norms: `Rqc.re_star_dotProduct_self` (`re ⟨x, x⟩ = Σ ‖xᵢ‖²`),
  `Rqc.sum_norm_sq_mulVec_of_isometry` (`Mᴴ M = 1` preserves `Σ ‖xᵢ‖²`);
* `Rqc.posDef_conjTranspose_mul_self_of_isUnit`, `Rqc.posDef_mul_conjTranspose_self_of_isUnit`: `Gᴴ G` and `G Gᴴ` are
  positive definite for invertible `G`;
* `Rqc.reindex_mul_equiv`, `Rqc.reindex_conjTranspose_equiv`, `Rqc.trace_reindex_equiv`: `Matrix.reindex e e` along an
  equivalence is multiplicative, commutes with `ᴴ` and preserves the trace (any finite index types);
* `Rqc.eq_sum_smul_single`: expansion in matrix units; `Rqc.kron_sub`, `Rqc.sub_kron`: Kronecker products of differences.
-/

open Matrix

namespace Rqc

variable {d : ℕ}

theorem mul_pow_succ_eq (P Q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : (P * Q) ^ (n + 1) = P * (Q * P) ^ n * Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

theorem trace_pow_mul_comm (P Q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : ((P * Q) ^ n).trace = ((Q * P) ^ n).trace := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_pow_succ_eq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ]

/-- the trace of a product of two Hermitian matrices is real -/
theorem trace_mul_herm_real {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp h)

/-- the trace of a product of two Hermitian matrices is real -/
theorem trace_mul_eq_ofReal {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (P * Q).trace = (((P * Q).trace.re : ℝ) : ℂ) := by
  have h : (starRingEnd ℂ) (P * Q).trace = (P * Q).trace := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, hQ.eq,
      Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.1 h).symm

theorem trace_eq_ofReal {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) : P.trace = ((P.trace.re : ℝ) : ℂ) := by
  simpa using trace_mul_eq_ofReal hP Matrix.isHermitian_one

section PsdTrace

open scoped ComplexOrder MatrixOrder

/-- `re tr(P Q) ≥ 0` for `P, Q ⪰ 0` -/
theorem re_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hQ)
  rw [show Q = yᴴ * y from hy]
  have h := (hP.mul_mul_conjTranspose_same y).trace_nonneg
  have e : (P * (yᴴ * y)).trace = (y * P * yᴴ).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

end PsdTrace

section Isometry

/-- `V X Vᴴ · V Z Vᴴ = V (X Z) Vᴴ` for an isometry `Vᴴ V = 1` -/
theorem conj_mul_conj_of_isometry {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1)
    (X Z : Matrix (Fin d) (Fin d) ℂ) : V * X * Vᴴ * (V * Z * Vᴴ) = V * (X * Z) * Vᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

/-- `tr(V X Vᴴ) = tr X` for an isometry `Vᴴ V = 1` -/
theorem trace_conj_of_isometry {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1)
    (X : Matrix (Fin d) (Fin d) ℂ) : (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

end Isometry

section VectorNorm

variable {n : Type*} [Fintype n]

/-- `⟨x, x⟩ = Σᵢ ‖xᵢ‖²` as a complex number -/
theorem star_dotProduct_self_eq (x : n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- `re ⟨x, x⟩ = Σᵢ ‖xᵢ‖²` -/
theorem re_star_dotProduct_self (x : n → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]

theorem sum_norm_sq_nonneg (x : n → ℂ) : 0 ≤ ∑ i, ‖x i‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `Mᴴ M = 1` preserves the Euclidean norm -/
theorem sum_norm_sq_mulVec_of_isometry [DecidableEq n] (M : Matrix n n ℂ) (hM : Mᴴ * M = 1)
    (x : n → ℂ) : ∑ i, ‖(M *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [← re_star_dotProduct_self, ← re_star_dotProduct_self, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, hM, one_mulVec]

end VectorNorm

section GramPosDef

open scoped ComplexOrder

/-- `Gᴴ G` is positive definite for invertible `G` -/
theorem posDef_conjTranspose_mul_self_of_isUnit {G : Matrix (Fin d) (Fin d) ℂ} (hG : IsUnit G.det) :
    (Gᴴ * G).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self G (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).2 hG))

/-- `G Gᴴ` is positive definite for invertible `G` -/
theorem posDef_mul_conjTranspose_self_of_isUnit {G : Matrix (Fin d) (Fin d) ℂ} (hG : IsUnit G.det) :
    (G * Gᴴ).PosDef := by
  have := posDef_conjTranspose_mul_self_of_isUnit (G := Gᴴ) (by rw [det_conjTranspose]; exact hG.star)
  simpa using this

end GramPosDef

/-! ## Reindexing by an equivalence -/

section reindex

variable {ι κ : Type*}

theorem reindex_mul_equiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M N : Matrix ι ι ℂ) :
    Matrix.reindex e e (M * N) = Matrix.reindex e e M * Matrix.reindex e e N := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem reindex_conjTranspose_equiv (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    Matrix.reindex e e (Mᴴ) = (Matrix.reindex e e M)ᴴ := rfl

theorem trace_reindex_equiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

end reindex

/-! ## Matrix units and Kronecker products -/

section Kronecker

open scoped Kronecker

variable {m n k l : Type*}

/-- A matrix is the combination of the matrix units with its entries as coefficients. -/
theorem eq_sum_smul_single [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (X : Matrix m n ℂ) :
    X = ∑ j, ∑ k, X j k • Matrix.single j k (1 : ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp [Matrix.smul_single]

theorem kron_sub (B : Matrix m n ℂ) (Z Z' : Matrix k l ℂ) : B ⊗ₖ (Z - Z') = B ⊗ₖ Z - B ⊗ₖ Z' := by
  ext
  simp [mul_sub]

theorem sub_kron (B B' : Matrix m n ℂ) (Z : Matrix k l ℂ) : (B - B') ⊗ₖ Z = B ⊗ₖ Z - B' ⊗ₖ Z := by
  ext
  simp [sub_mul]

end Kronecker

end Rqc
