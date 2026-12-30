import Mathlib

/-!
# Fourth roots of positive definite matrices, and Cauchy–Schwarz for the trace

* `exists_fourth_root`: a positive definite `σ` is `P⁴` for an invertible Hermitian `P` that commutes with every matrix
  that commutes with `σ`.
* `re_trace_mul_sq_le`: `(Re tr(C B))² ≤ tr(C C†) tr(B† B)`.

They serve to bound the trace norm of a matrix `P B P` by the Hilbert–Schmidt norm of `B`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- Cauchy–Schwarz for the Hilbert–Schmidt inner product. -/
theorem re_trace_mul_sq_le (C B : Matrix m m ℂ) :
    (C * B).trace.re ^ 2 ≤ (C * Cᴴ).trace.re * (Bᴴ * B).trace.re := by
  have h : ∀ x : ℝ, 0 ≤ (Bᴴ * B).trace.re * (x * x) + 2 * (C * B).trace.re * x + (C * Cᴴ).trace.re := fun x => by
    have h0 := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (Cᴴ + (x : ℂ) • B)).trace_nonneg).1
    have hc : (Bᴴ * Cᴴ).trace.re = (C * B).trace.re := by
      rw [← conjTranspose_mul, trace_conjTranspose, Complex.star_def, Complex.conj_re]
    have he : ((Cᴴ + (x : ℂ) • B)ᴴ * (Cᴴ + (x : ℂ) • B)).trace.re =
        (Bᴴ * B).trace.re * (x * x) + 2 * (C * B).trace.re * x + (C * Cᴴ).trace.re := by
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose, Complex.star_def,
        Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hc]
      ring
    linarith
  have h' := discrim_le_zero h
  rw [discrim] at h'
  linarith

/-- A matrix that commutes with a diagonal matrix commutes with every function of it. -/
theorem mul_diagonal_comp_comm {M : Matrix m m ℂ} {d : m → ℝ}
    (h : M * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (d i : ℂ)) * M) (f : ℝ → ℝ) :
    M * diagonal (fun i => (f (d i) : ℂ)) = diagonal (fun i => (f (d i) : ℂ)) * M := by
  ext i j
  have hij := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul] at hij ⊢
  by_cases h0 : M i j = 0
  · simp [h0]
  · rw [mul_comm] at hij
    have hd : d j = d i := by exact_mod_cast mul_right_cancel₀ h0 hij
    rw [hd, mul_comm]

/-- `V f(d) V†`: the function `f` of the matrix with eigenvalues `d` and eigenvectors the columns of `V`. -/
def conjDiagonal (V : Matrix m m ℂ) (d : m → ℝ) : Matrix m m ℂ := V * diagonal (fun i => (d i : ℂ)) * Vᴴ

theorem conjDiagonal_mul {V : Matrix m m ℂ} (hV : Vᴴ * V = 1) (d d' : m → ℝ) :
    conjDiagonal V d * conjDiagonal V d' = conjDiagonal V fun i => d i * d' i := by
  have h (D D' : Matrix m m ℂ) : V * D * Vᴴ * (V * D' * Vᴴ) = V * (D * (Vᴴ * V) * D') * Vᴴ := by
    simp only [Matrix.mul_assoc]
  rw [conjDiagonal, conjDiagonal, h, hV, Matrix.mul_one, diagonal_mul_diagonal, conjDiagonal]
  simp only [Complex.ofReal_mul]

theorem conjTranspose_conjDiagonal (V : Matrix m m ℂ) (d : m → ℝ) : (conjDiagonal V d)ᴴ = conjDiagonal V d := by
  have h : (diagonal fun i => (d i : ℂ))ᴴ = diagonal fun i => (d i : ℂ) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => Complex.conj_ofReal (d i))
  rw [conjDiagonal, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]

theorem conjDiagonal_one {V : Matrix m m ℂ} (hV : V * Vᴴ = 1) {d : m → ℝ} (hd : ∀ i, d i = 1) :
    conjDiagonal V d = 1 := by
  simp only [conjDiagonal, hd, Complex.ofReal_one, diagonal_one, Matrix.mul_one, hV]

/-- What commutes with a matrix commutes with every function of it. -/
theorem conjDiagonal_comm {V : Matrix m m ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) {d : m → ℝ} {T : Matrix m m ℂ}
    (hT : T * conjDiagonal V d = conjDiagonal V d * T) (f : ℝ → ℝ) :
    T * conjDiagonal V (fun i => f (d i)) = conjDiagonal V (fun i => f (d i)) * T := by
  have hl (D : Matrix m m ℂ) : Vᴴ * (T * (V * D * Vᴴ)) * V = Vᴴ * T * V * D := by
    rw [show Vᴴ * (T * (V * D * Vᴴ)) * V = Vᴴ * T * V * D * (Vᴴ * V) by simp only [Matrix.mul_assoc], hV,
      Matrix.mul_one]
  have hr (D : Matrix m m ℂ) : Vᴴ * (V * D * Vᴴ * T) * V = D * (Vᴴ * T * V) := by
    rw [show Vᴴ * (V * D * Vᴴ * T) * V = (Vᴴ * V) * (D * (Vᴴ * T * V)) by simp only [Matrix.mul_assoc], hV,
      Matrix.one_mul]
  have hinj {A B : Matrix m m ℂ} (h : Vᴴ * A * V = Vᴴ * B * V) : A = B := by
    have h' (C : Matrix m m ℂ) : V * (Vᴴ * C * V) * Vᴴ = C := by
      rw [show V * (Vᴴ * C * V) * Vᴴ = (V * Vᴴ) * C * (V * Vᴴ) by simp only [Matrix.mul_assoc], hV', Matrix.one_mul,
        Matrix.mul_one]
    rw [← h' A, h, h']
  refine hinj ?_
  rw [conjDiagonal, hl, hr]
  refine mul_diagonal_comp_comm ?_ f
  rw [← hl, ← hr]
  exact congrArg (fun A => Vᴴ * A * V) hT

/-- A positive definite matrix `σ` has an invertible Hermitian fourth root that commutes with every matrix that commutes
with `σ`. -/
theorem exists_fourth_root {σ : Matrix m m ℂ} (hσ : σ.PosDef) :
    ∃ P Q : Matrix m m ℂ, Pᴴ = P ∧ Qᴴ = Q ∧ P * Q = 1 ∧ Q * P = 1 ∧ P * P * (P * P) = σ ∧
      ∀ T : Matrix m m ℂ, T * σ = σ * T → T * P = P * T := by
  obtain ⟨V, d, hV, hV', hd, hσV⟩ : ∃ (V : Matrix m m ℂ) (d : m → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ (∀ i, 0 < d i) ∧
      σ = conjDiagonal V d :=
    ⟨hσ.1.eigenvectorUnitary, hσ.1.eigenvalues, (Unitary.mem_iff.mp hσ.1.eigenvectorUnitary.2).1,
      (Unitary.mem_iff.mp hσ.1.eigenvectorUnitary.2).2, hσ.eigenvalues_pos, hσ.1.spectral_theorem⟩
  have hr (i : m) : √(√(d i)) ≠ 0 := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hd i))).ne'
  refine ⟨conjDiagonal V fun i => √(√(d i)), conjDiagonal V fun i => (√(√(d i)))⁻¹, conjTranspose_conjDiagonal _ _,
    conjTranspose_conjDiagonal _ _, ?_, ?_, ?_, fun T hT => ?_⟩
  · rw [conjDiagonal_mul hV, conjDiagonal_one hV' fun i => mul_inv_cancel₀ (hr i)]
  · rw [conjDiagonal_mul hV, conjDiagonal_one hV' fun i => inv_mul_cancel₀ (hr i)]
  · rw [conjDiagonal_mul hV, conjDiagonal_mul hV, hσV]
    refine congrArg (conjDiagonal V) (funext fun i => ?_)
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (hd i).le]
  · rw [hσV] at hT
    exact conjDiagonal_comm hV hV' hT fun x => √(√x)

end Rqc
