import RqcLean.Haar.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Conjugation by a unitary: `cj`

`cj U X = U X U†` (an `abbrev`), the single conjugation API of the core (`cp C U` is the same matrix with
the arguments flipped, kept as a `def` with the bridge `cp_eq_cj`; `Ct`, `pivCt`, `Cu`, `sig` follow in
later waves).  Basic facts: multiplicativity, trace invariance, continuity (also of the flipped form
`U† X U`, `continuous_V`), positive definiteness (`cj_posDef`), Hermiticity (`cp_herm`).
-/

open MeasureTheory Matrix Set

noncomputable section

namespace Rqc

variable {d : ℕ}

/-! ## `U X U†` -/

/-- `U X U†` -/
abbrev cj (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ)

theorem cj_mul (U : UG d) (X Y : Matrix (Fin d) (Fin d) ℂ) : cj U X * cj U Y = cj U (X * Y) := by
  simp only [cj]
  calc (U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ) *
        ((U : Matrix (Fin d) (Fin d) ℂ) * Y * star (U : Matrix (Fin d) (Fin d) ℂ))
      = (U : Matrix (Fin d) (Fin d) ℂ) * X * (star (U : Matrix (Fin d) (Fin d) ℂ) * U) * Y *
          star (U : Matrix (Fin d) (Fin d) ℂ) := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) * (X * Y) * star (U : Matrix (Fin d) (Fin d) ℂ) := by
        rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem trace_cj (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : (cj U X).trace = X.trace := by
  simp only [cj]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

theorem continuous_conj (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ) * X * star (U : Matrix (Fin d) (Fin d) ℂ) :=
  (continuous_coe.matrix_mul continuous_const).matrix_mul continuous_coe.matrix_conjTranspose

theorem continuous_V (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ) :=
  (continuous_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_coe

theorem cj_cj (V W : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    cj V (cj W X) = cj (V * W) X := by
  simp only [cj, UnitaryGroup.mul_apply, star_mul, Matrix.mul_assoc]

open scoped ComplexOrder in
theorem cj_posDef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (V : UG d) :
    (cj V X).PosDef := by
  have h := hX.conjTranspose_mul_mul_same (B := star (V : Matrix (Fin d) (Fin d) ℂ))
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_star_unitary V)))
  simpa [cj, Matrix.star_eq_conjTranspose] using h

/-! ## The flipped form `cp C U = U C U†` and real parts of traces -/

/-- `U C U†` -/
def cp (C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ) * C * star (U : Matrix (Fin d) (Fin d) ℂ)

theorem continuous_cp (C : Matrix (Fin d) (Fin d) ℂ) : Continuous (cp (d := d) C) :=
  (continuous_coe.matrix_mul continuous_const).matrix_mul continuous_coe.matrix_conjTranspose

theorem cp_herm {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) (U : UG d) : (cp C U).IsHermitian := by
  unfold Matrix.IsHermitian cp
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hC.eq, Matrix.mul_assoc]

theorem cp_mul_cp (C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : cp C U * cp C U = cp (C * C) U := by
  have h : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    simp
  unfold cp
  calc (U : Matrix (Fin d) (Fin d) ℂ) * C * star (U : Matrix (Fin d) (Fin d) ℂ) * ((U : Matrix (Fin d) (Fin d) ℂ) * C * star (U : Matrix (Fin d) (Fin d) ℂ))
      = (U : Matrix (Fin d) (Fin d) ℂ) * C * (star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)) * C * star (U : Matrix (Fin d) (Fin d) ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem trace_cp (C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : (cp C U).trace = C.trace := by
  have h : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    simp
  unfold cp
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- bridge to the standard conjugation: `cp C U = cj U C` (definitional) -/
theorem cp_eq_cj (C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : cp C U = cj U C := rfl

end Rqc
