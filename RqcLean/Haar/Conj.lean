import RqcLean.Haar.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Conjugation by a unitary: `cj`

`cj U X = U X U†` (an `abbrev`) is the conjugation API of the core: the degree-one and degree-two twirls (`twirl`,
`twirl2g`), the diagonal moment tables (`Rqc.Cubic.Ct c U = cj U (diag c)`) and the real-trace corollaries are all
stated with it.  `cjι U X` is the same expression for `U : UGι ι` on an arbitrary finite index type (`cj_eq_cjι` is
`rfl`), with the three facts that the generic twirls need (`trace_cjι`, `cjι_cjι`, `continuous_cjι`); their `Fin d`
forms `trace_cj`, `cj_cj`, `continuous_cj` are one-line corollaries.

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

/-! ## `U X U†` on an arbitrary index type -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `U X U†` on an arbitrary index type (`cj U X = cjι U X` for `UG d`, by `rfl`) -/
abbrev cjι (U : UGι ι) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ

theorem trace_cjι (U : UGι ι) (X : Matrix ι ι ℂ) : (cjι U X).trace = X.trace := by
  simp only [cjι]
  rw [Matrix.trace_mul_cycle, conjTranspose_mul_self_of_mem_unitaryGroup U.2, Matrix.one_mul]

theorem cjι_cjι (V W : UGι ι) (X : Matrix ι ι ℂ) : cjι V (cjι W X) = cjι (V * W) X := by
  simp only [cjι, UnitaryGroup.mul_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem continuous_cjι (X : Matrix ι ι ℂ) : Continuous fun U : UGι ι => cjι U X :=
  (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose

end Generic

/-! ## `U X U†` -/

/-- `U X U†` -/
abbrev cj (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ

/-- `cj` is `cjι` at the index type `Fin d` -/
theorem cj_eq_cjι (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : cj U X = cjι U X := rfl

theorem cj_mul (U : UG d) (X Y : Matrix (Fin d) (Fin d) ℂ) : cj U X * cj U Y = cj U (X * Y) := by
  simp only [cj]
  calc (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ *
        ((U : Matrix (Fin d) (Fin d) ℂ) * Y * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
      = (U : Matrix (Fin d) (Fin d) ℂ) * X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * U) * Y *
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin d) (Fin d) ℂ) * (X * Y) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        rw [conjTranspose_mul_self_of_mem_unitaryGroup U.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem trace_cj (U : UG d) (X : Matrix (Fin d) (Fin d) ℂ) : (cj U X).trace = X.trace :=
  trace_cjι U X

theorem cj_cj (V W : UG d) (X : Matrix (Fin d) (Fin d) ℂ) :
    cj V (cj W X) = cj (V * W) X :=
  cjι_cjι V W X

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
  exact mul_conjTranspose_self_of_mem_unitaryGroup U.2

theorem continuous_cj (X : Matrix (Fin d) (Fin d) ℂ) : Continuous fun U : UG d => cj U X :=
  continuous_cjι X

theorem continuous_V (X : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ) :=
  (continuous_coe.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_coe

open scoped ComplexOrder in
theorem cj_posDef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (V : UG d) :
    (cj V X).PosDef := by
  have h := hX.conjTranspose_mul_mul_same (B := (V : Matrix (Fin d) (Fin d) ℂ)ᴴ)
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_conjTranspose_unitary V)))
  simpa [cj] using h

open scoped ComplexOrder in
theorem cj_posSemidef {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (V : UG d) :
    (cj V X).PosSemidef := by
  have h := hX.mul_mul_conjTranspose_same (V : Matrix (Fin d) (Fin d) ℂ)
  simpa [cj] using h

theorem isHermitian_cj {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) (U : UG d) :
    (cj U C).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [cj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC.eq, Matrix.mul_assoc]

/-! ## The two conventions `U X U†` and `U† X U` -/

/-- The conventions `U X U†` and `U† X U` are exchanged by `U ↦ U⁻¹`: for any function `F` of two matrices,
the Haar integral of `F (cj U P) (cj U Q)` equals the same integral with `U† P U` and `U† Q U`. -/
theorem integral_cj_comp₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → E) (P Q : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U : UG d, F (cj U P) (cj U Q) ∂haarU
      = ∫ U : UG d, F ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ))
          ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ)) ∂haarU := by
  rw [← integral_inv_eq_self (fun U : UG d => F ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P *
    (U : Matrix (Fin d) (Fin d) ℂ)) ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show F (cj U P) (cj U Q) = F (((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ)ᴴ * P *
      ((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ))
    (((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * ((U⁻¹ : UG d) : Matrix (Fin d) (Fin d) ℂ))
  simp only [coe_inv_unitaryGroup, Matrix.conjTranspose_conjTranspose, cj]

/-- One-matrix form of `integral_cj_comp₂`: any Haar integral of a function of `cj U C` equals the same
integral with `U† C U`. -/
theorem integral_cj_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Matrix (Fin d) (Fin d) ℂ → E) (C : Matrix (Fin d) (Fin d) ℂ) :
    ∫ U : UG d, F (cj U C) ∂haarU
      = ∫ U : UG d, F ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * C * (U : Matrix (Fin d) (Fin d) ℂ)) ∂haarU :=
  integral_cj_comp₂ (fun M _ => F M) C C

end Rqc
