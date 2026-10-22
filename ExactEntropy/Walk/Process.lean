import RqcLean.Matrix.Pivot
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.PosDef
import RqcLean.Matrix.Frobenius
import RqcLean.Haar.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv -- W4a: keeps the import closure of the old chain
import Mathlib.Analysis.Calculus.Deriv.Slope -- W4a: keeps the import closure of the old chain
import Mathlib.LinearAlgebra.Vandermonde -- W4a: keeps the import closure of the old chain

/-!
# The monitored walk `W_t = U_{t-1} B ⋯ U_0 B`

For a fixed `B : Matrix (Fin d) (Fin d) ℂ` and unitaries `U : Fin t → U(d)` we define
`W_t = U_{t-1} B ⋯ U_1 B U_0 B` (with `W_0 = 1`), the process `X_t = W_t† W_t`, and the path measure
`P t = ⊗_{k<t} haarU` on `U(d)^t`. The recursion used throughout is
`W_{t+1}(U) = W_t(U_1, …, U_t) · (U_0 B)` (`W_succ`), i.e. the *first* factor `U_0 B` is peeled off
on the right.

Main facts: `X_t` is continuous in `U`, positive definite when `B` is invertible, with explicit
two-sided quadratic-form bounds (Frobenius constants), and `det X_t = det (B† B)^t`.
-/

open Rqc
open MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace Walk

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)

/-- `W_t = U_{t-1} B ⋯ U_0 B` (`U : Fin t → U(d)`), `W_0 = 1`; recursion
`W_{t+1}(U) = W_t(U_1, …, U_t) · U_0 B`. -/
def W : (t : ℕ) → (Fin t → Rqc.UG d) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | t + 1, U => W t (Fin.tail U) * ((U 0 : Matrix (Fin d) (Fin d) ℂ) * B)

/-- the process `X_t = W_t† W_t` -/
def X (t : ℕ) (U : Fin t → Rqc.UG d) : Matrix (Fin d) (Fin d) ℂ :=
  star (W B t U) * W B t U

/-- the path measure: product Haar measure on `U(d)^t` -/
def P (t : ℕ) : Measure (Fin t → Rqc.UG d) := Measure.pi fun _ => Rqc.haarU

instance (t : ℕ) : IsProbabilityMeasure (P (d := d) t) := by
  unfold P; infer_instance

@[simp] theorem W_zero (U : Fin 0 → Rqc.UG d) : W B 0 U = 1 := rfl

theorem W_succ (t : ℕ) (U : Fin (t + 1) → Rqc.UG d) :
    W B (t + 1) U = W B t (Fin.tail U) * ((U 0 : Matrix (Fin d) (Fin d) ℂ) * B) := rfl

theorem W_cons (t : ℕ) (u : Rqc.UG d) (U : Fin t → Rqc.UG d) :
    W B (t + 1) (Fin.cons u U) = W B t U * ((u : Matrix (Fin d) (Fin d) ℂ) * B) := by
  rw [W_succ, Fin.tail_cons, Fin.cons_zero]

@[simp] theorem X_zero (U : Fin 0 → Rqc.UG d) : X B 0 U = 1 := by
  simp [X]

theorem continuous_W (t : ℕ) : Continuous (W B t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    have h1 : Continuous fun U : Fin (t + 1) → Rqc.UG d => W B t (Fin.tail U) :=
      ih.comp (continuous_pi fun i => continuous_apply _)
    have h2 : Continuous fun U : Fin (t + 1) → Rqc.UG d =>
        ((U 0 : Rqc.UG d) : Matrix (Fin d) (Fin d) ℂ) :=
      Rqc.continuous_coe.comp (continuous_apply 0)
    exact h1.matrix_mul (h2.matrix_mul continuous_const)

theorem continuous_X (t : ℕ) : Continuous (X B t) := by
  have h := continuous_W B t
  exact h.star.matrix_mul h

/-! ## Determinants -/

theorem isUnit_det_W (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) :
    IsUnit (W B t U).det := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [W_succ, Matrix.det_mul, Matrix.det_mul]
    refine (ih _).mul ((IsUnit.of_mul_eq_one_right _ (Rqc.star_det_mul_det_eq_one (U 0))).mul hB)

theorem isUnit_W (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) : IsUnit (W B t U) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_W B hB t U)

theorem X_posDef (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) : (X B t U).PosDef := by
  unfold X
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit (isUnit_W B hB t U))

theorem det_X (t : ℕ) (U : Fin t → Rqc.UG d) : (X B t U).det = (Bᴴ * B).det ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hX : X B (t + 1) U = star ((U 0 : Matrix (Fin d) (Fin d) ℂ) * B) * X B t (Fin.tail U) *
        ((U 0 : Matrix (Fin d) (Fin d) ℂ) * B) := by
      simp only [X, W_succ, star_mul, Matrix.mul_assoc]
    rw [hX, Matrix.det_mul, Matrix.det_mul, ih, pow_succ]
    simp only [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_mul,
      Matrix.conjTranspose_mul] at *
    have hu := Rqc.star_det_mul_det_eq_one (U 0)
    linear_combination (star B.det * B.det * (star B.det * B.det) ^ t) * hu

/-! ## Quadratic-form bounds -/

theorem normSq_W_le (t : ℕ) (U : Fin t → Rqc.UG d) (x : Fin d → ℂ) :
    ∑ i, ‖(W B t U *ᵥ x) i‖ ^ 2 ≤ frobSq B ^ t * ∑ i, ‖x i‖ ^ 2 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [W_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine (ih _ _).trans ?_
    rw [sum_norm_sq_unitary_mulVec, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (normSq_mulVec_le B x) (pow_nonneg (frobSq_nonneg B) _)

theorem normSq_le_W (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) (x : Fin d → ℂ) :
    ∑ i, ‖x i‖ ^ 2 ≤ frobSq B⁻¹ ^ t * ∑ i, ‖(W B t U *ᵥ x) i‖ ^ 2 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [W_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hinv : B⁻¹ *ᵥ (B *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
    have h1 := normSq_mulVec_le B⁻¹ (B *ᵥ x)
    rw [hinv] at h1
    calc ∑ i, ‖x i‖ ^ 2 ≤ frobSq B⁻¹ * ∑ i, ‖((U 0 : Matrix (Fin d) (Fin d) ℂ) *ᵥ (B *ᵥ x)) i‖ ^ 2 := by
          rw [sum_norm_sq_unitary_mulVec]; exact h1
      _ ≤ frobSq B⁻¹ * (frobSq B⁻¹ ^ t * ∑ i, ‖(W B t (Fin.tail U) *ᵥ
            ((U 0 : Matrix (Fin d) (Fin d) ℂ) *ᵥ (B *ᵥ x))) i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ih _ _) (frobSq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

/-- the quadratic form of `X_t` is `|W_t x|²` -/
theorem X_quad (t : ℕ) (U : Fin t → Rqc.UG d) (x : Fin d → ℂ) :
    (star x ⬝ᵥ (X B t U *ᵥ x)).re = ∑ i, ‖(W B t U *ᵥ x) i‖ ^ 2 := by
  rw [X, ← Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, ← re_star_dotProduct_self]

/-- **Spectral bounds**: `a |x|² ≤ x† X_t x ≤ b |x|²` with `a = ‖B⁻¹‖_F^{-2t}`, `b = ‖B‖_F^{2t}`. -/
theorem X_quad_bounds (hB : IsUnit B.det) (t : ℕ) (U : Fin t → Rqc.UG d) (x : Fin d → ℂ) :
    (frobSq B⁻¹)⁻¹ ^ t * ∑ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ (X B t U *ᵥ x)).re ∧
      (star x ⬝ᵥ (X B t U *ᵥ x)).re ≤ frobSq B ^ t * ∑ i, ‖x i‖ ^ 2 := by
  rw [X_quad]
  refine ⟨?_, normSq_W_le B t U x⟩
  have h := normSq_le_W B hB t U x
  have hq := sum_norm_sq_nonneg (W B t U *ᵥ x)
  have hf := frobSq_nonneg B⁻¹
  rcases hf.eq_or_lt with h0 | hpos
  · rw [← h0, _root_.inv_zero]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at h ⊢
    · rw [zero_pow ht.ne', zero_mul]; exact hq
  · rw [inv_pow, inv_mul_le_iff₀ (pow_pos hpos t)]
    exact h

end Walk

#print axioms Walk.X_posDef
#print axioms Walk.X_quad_bounds
#print axioms Walk.det_X
#print axioms Walk.continuous_X
