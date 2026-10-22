import RqcLean.Haar.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Conjugation by a unitary: `cj`

`cj U X = U X U†` (an `abbrev`) is the conjugation API of the core: the degree-one and degree-two twirls (`twirl`,
`twirl2g`), the diagonal moment tables (`Rqc.Cubic.Ct c U = cj U (diag c)`) and the real-trace corollaries are all
stated with it.

* multiplicativity and composition: `cj_mul`, `cj_cj`; linearity: `cj_add`, `cj_sub`, `cj_smul`, `cj_one`;
* the trace is invariant (`trace_cj`); `cj` is continuous in `U` (`continuous_cj`, and `continuous_V` for the flipped
  form `U† X U`);
* positivity and Hermiticity are preserved (`cj_posDef`, `cj_posSemidef`, `isHermitian_cj`);
* `integral_cj_comp` and `integral_cj_comp₂` exchange the two conventions `U X U†` and `U† X U` inside a Haar
  integral (inversion invariance of `haarU`).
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

theorem cj_cj (V W : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    cj V (cj W X) = cj (V * W) X := by
  simp only [cj, UnitaryGroup.mul_apply, star_mul, Matrix.mul_assoc]

theorem cj_add (U : UG d) (X Y : Matrix (Fin d) (Fin d) ℂ) : cj U (X + Y) = cj U X + cj U Y := by
  simp only [cj, Matrix.mul_add, Matrix.add_mul]

theorem cj_sub (U : UG d) (X Y : Matrix (Fin d) (Fin d) ℂ) : cj U (X - Y) = cj U X - cj U Y := by
  simp only [cj, Matrix.mul_sub, Matrix.sub_mul]

theorem cj_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] (U : UG d) (a : R) (X : Matrix (Fin d) (Fin d) ℂ) :
    cj U (a • X) = a • cj U X := by
  simp only [cj, Matrix.mul_smul, Matrix.smul_mul]

theorem cj_one (U : UG d) : cj U 1 = 1 := by
  simp only [cj, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp U.2

theorem continuous_cj (X : Matrix (Fin d) (Fin d) ℂ) : Continuous fun U : UG d => cj U X :=
  (continuous_coe.matrix_mul continuous_const).matrix_mul continuous_coe.matrix_conjTranspose

@[deprecated continuous_cj (since := "2026-10-21")]
theorem continuous_conj (X : Matrix (Fin d) (Fin d) ℂ) : Continuous fun U : UG d => cj U X :=
  continuous_cj X

theorem continuous_V (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ) :=
  (continuous_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_coe

open scoped ComplexOrder in
theorem cj_posDef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (V : UG d) :
    (cj V X).PosDef := by
  have h := hX.conjTranspose_mul_mul_same (B := star (V : Matrix (Fin d) (Fin d) ℂ))
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_star_unitary V)))
  simpa [cj, Matrix.star_eq_conjTranspose] using h

open scoped ComplexOrder in
theorem cj_posSemidef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (V : UG d) :
    (cj V X).PosSemidef := by
  have h := hX.mul_mul_conjTranspose_same (V : Matrix (Fin d) (Fin d) ℂ)
  simpa [cj, Matrix.star_eq_conjTranspose] using h

theorem isHermitian_cj {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) (U : UG d) :
    (cj U C).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [cj, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC.eq, Matrix.mul_assoc]

/-! ## The two conventions `U X U†` and `U† X U` -/

/-- The conventions `U X U†` and `U† X U` are exchanged by `U ↦ U⁻¹`: for any function `F` of two matrices,
the Haar integral of `F (cj U P) (cj U Q)` equals the same integral with `U† P U` and `U† Q U`. -/
theorem integral_cj_comp₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → E) (P Q : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U : UG d, F (cj U P) (cj U Q) ∂haarU
      = ∫ U : UG d, F (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))
          (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ)) ∂haarU := by
  rw [← integral_inv_eq_self (fun U : UG d => F (star (U : Matrix (Fin d) (Fin d) ℂ) * P *
    (U : Matrix (Fin d) (Fin d) ℂ)) (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show F (cj U P) (cj U Q) = F (star ((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ) * P *
      ((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ))
    (star ((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ) * Q * ((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ))
  simp only [UnitaryGroup.inv_apply, star_star, cj]

/-- One-matrix form of `integral_cj_comp₂`: any Haar integral of a function of `cj U C` equals the same
integral with `U† C U`. -/
theorem integral_cj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Matrix (Fin d) (Fin d) ℂ → E) (C : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U : UG d, F (cj U C) ∂haarU
      = ∫ U : UG d, F (star (U : Matrix (Fin d) (Fin d) ℂ) * C * (U : Matrix (Fin d) (Fin d) ℂ)) ∂haarU :=
  integral_cj_comp₂ (fun M _ => F M) C C

end Rqc
