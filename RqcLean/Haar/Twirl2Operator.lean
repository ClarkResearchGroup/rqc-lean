import RqcLean.Haar.Commutant
import RqcLean.Haar.Index
import RqcLean.Haar.MatrixIntegral
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The degree-two Haar twirl in operator form

For an **arbitrary** operator `X` on `ℂ^ι ⊗ ℂ^ι`, `ι` a finite index type with `card ι ≥ 2`,
`∫ (U ⊗ U) X (U ⊗ U)† dU = a • 1 + b • swapOp`,
`a = (tr X − tr(swapOp · X)/n)/(n²−1)`, `b = (tr(swapOp · X) − tr X/n)/(n²−1)`, `n = card ι`
(`twirl2_operatorι`; `twirl2_operator` is its form for `ι = Fin d`).  The proof is the commutant argument: the
integral is `V ⊗ V`-invariant, hence `x • 1 + y • swapOp` by `eq_of_invariantι`; the two numbers `x, y` are then read
off from `tr T = tr X` and `tr(swapOp · T) = tr(swapOp · X)` (both are conjugation invariants because
`swapOp` commutes with `U ⊗ U`).  This is the commutant proof of the degree-two twirl (the product form
`twirl2gι_eq` of `RqcLean.Haar.Twirl2` is its case `X = A ⊗ B`); `RqcLean.Haar.Weingarten.Degree2` gives an
independent derivation of the same statement from the degree-`k` Weingarten calculus
(`twirl2_operator_of_weingarten`).

The integral is written as an explicit entrywise integral `Matrix.of fun p q => ∫ U, … p q ∂haarι ι`
(the form used by `integral_conj_invariantι` and `twirl2gι`; it is `mint (haarι ι)` of the integrand, for the index
type `ι × ι`).

## Every degree-two moment is a linear function of one twirl

A degree-`(2,2)` moment of a Haar unitary is `∫ U_{ij} U_{kl} conj(U_{mn}) conj(U_{pq}) dU`.
With the matrix unit `E = E_{(j,l),(n,q)}` on `ℂ^ι ⊗ ℂ^ι` one has
`((U ⊗ U) E (U ⊗ U)†) (i,k) (m,p) = U_{ij} U_{kl} conj(U_{mn}) conj(U_{pq})`,
so every such moment is an entry of `twirl2_operatorι`'s left-hand side for a suitable `X`.  Since the
right-hand side depends on `X` only through the two linear functionals `X ↦ tr X` and
`X ↦ tr(swapOp · X)`, every degree-two moment is an explicit linear function of `X`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc

section Nat

variable {d : ℕ}

theorem natCast_ne_zero_of_two_le (hd : 2 ≤ d) : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)

theorem natCast_sq_sub_one_ne_zero (hd : 2 ≤ d) : (d : ℂ) ^ 2 - 1 ≠ 0 := by
  intro h0
  have : ((d : ℝ) ^ 2 - 1 : ℝ) = 0 := by exact_mod_cast h0
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

end Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The swap operator -/

section swap

theorem twirl2op_swapOp_mul_apply (M : Matrix (ι × ι) (ι × ι) ℂ) (p q : ι × ι) :
    (swapOp (ι := ι) * M) p q = M (p.2, p.1) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.2, p.1)]
  · simp [swapOp]
  · intro r _ hr
    have : ¬ (p.1 = r.2 ∧ p.2 = r.1) := by
      intro h; apply hr; ext <;> simp [h.1, h.2]
    simp [swapOp, this]
  · simp

theorem twirl2op_mul_swapOp_apply (M : Matrix (ι × ι) (ι × ι) ℂ) (p q : ι × ι) :
    (M * swapOp (ι := ι)) p q = M p (q.2, q.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q.2, q.1)]
  · simp [swapOp]
  · intro r _ hr
    have : ¬ (r.1 = q.2 ∧ r.2 = q.1) := by
      intro h; apply hr; ext <;> simp [h.1, h.2]
    simp [swapOp, this]
  · simp

theorem twirl2op_swapOp_mul_self :
    swapOp (ι := ι) * swapOp = (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
  ext p q
  rw [twirl2op_swapOp_mul_apply]
  simp only [swapOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · have : ¬ (p.2 = q.2 ∧ p.1 = q.1) := fun hh => h (Prod.ext hh.2 hh.1)
    simp [h, this]

omit [Fintype ι] in
/-- the swap operator is self-adjoint -/
theorem conjTranspose_swapOp : (swapOp : Matrix (ι × ι) (ι × ι) ℂ)ᴴ = swapOp := by
  ext x y
  simp only [swapOp, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
  exact if_congr ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩ rfl rfl

theorem twirl2op_trace_swapOp : (swapOp (ι := ι)).trace = (Fintype.card ι : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
  have hab : ∀ a b : ι, (a = b ∧ b = a) ↔ a = b := fun a b => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
  simp only [hab, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- the swap operator exchanges the two tensor factors -/
theorem twirl2op_swapOp_mul_kronecker (A B : Matrix ι ι ℂ) :
    swapOp * (A ⊗ₖ B) = (B ⊗ₖ A) * swapOp := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [twirl2op_swapOp_mul_apply, twirl2op_mul_swapOp_apply]
  simp only [Matrix.kronecker_apply]
  ring

theorem twirl2op_trace_swapOp_mul_kronecker (A B : Matrix ι ι ℂ) :
    (swapOp * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, twirl2op_swapOp_mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]

end swap

/-! ## `U ⊗ U` -/

/-- `U ⊗ U` as an operator on `ℂ^ι ⊗ ℂ^ι` (helper abbreviation for `twirl2_operatorι`). -/
abbrev twirl2op_kk (U : UGι ι) : Matrix (ι × ι) (ι × ι) ℂ :=
  (U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ)

theorem twirl2op_continuous_kk : Continuous fun U : UGι ι => twirl2op_kk U := by
  refine continuous_matrix fun p q => ?_
  exact (continuous_subtype_val.matrix_elem _ _).mul (continuous_subtype_val.matrix_elem _ _)

theorem twirl2op_kk_mul (V U : UGι ι) : twirl2op_kk (V * U) = twirl2op_kk V * twirl2op_kk U := by
  simp only [twirl2op_kk, Submonoid.coe_mul, Matrix.mul_kronecker_mul]

theorem twirl2op_conjTranspose_kk_mul_kk (U : UGι ι) : (twirl2op_kk U)ᴴ * twirl2op_kk U = 1 :=
  (mem_unitary_iff_conjTranspose.mp (Matrix.kronecker_mem_unitary U.2 U.2)).1

theorem twirl2op_continuous_kk_conj (X : Matrix (ι × ι) (ι × ι) ℂ) :
    Continuous fun U : UGι ι => twirl2op_kk U * X * (twirl2op_kk U)ᴴ :=
  (twirl2op_continuous_kk.matrix_mul continuous_const).matrix_mul twirl2op_continuous_kk.matrix_conjTranspose

theorem twirl2op_swapOp_mul_kk (U : UGι ι) : swapOp * twirl2op_kk U = twirl2op_kk U * swapOp := by
  simp only [twirl2op_kk, twirl2op_swapOp_mul_kronecker]

theorem twirl2op_trace_swapOp_mul_kk_conj (X : Matrix (ι × ι) (ι × ι) ℂ) (U : UGι ι) :
    (swapOp * (twirl2op_kk U * X * (twirl2op_kk U)ᴴ)).trace = (swapOp * X).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, twirl2op_swapOp_mul_kk, Matrix.mul_assoc (twirl2op_kk U) swapOp X,
    Matrix.trace_mul_cycle, twirl2op_conjTranspose_kk_mul_kk, Matrix.one_mul]

theorem twirl2op_trace_kk_conj (X : Matrix (ι × ι) (ι × ι) ℂ) (U : UGι ι) :
    (twirl2op_kk U * X * (twirl2op_kk U)ᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, twirl2op_conjTranspose_kk_mul_kk, Matrix.one_mul]

/-! ## The operator form of the degree-two twirl -/

/-- **Degree-two Haar twirl in operator form.** For every operator `X` on `ℂ^ι ⊗ ℂ^ι` (`n = card ι ≥ 2`),
`∫ (U ⊗ U) X (U ⊗ U)† dU = a • 1 + b • swapOp` with
`a = (tr X − tr(swapOp · X)/n)/(n²−1)` and `b = (tr(swapOp · X) − tr X/n)/(n²−1)`;
the integral is entrywise over the Haar probability measure `haarι ι` (`twirl2_operator` for `ι = Fin d`). -/
theorem twirl2_operatorι (hd : 2 ≤ Fintype.card ι) (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (Matrix.of fun p q => ∫ U : UGι ι,
        (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ)) * X *
          ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ))ᴴ) p q ∂haarι ι)
      = ((X.trace - (swapOp * X).trace / (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1)) •
          (1 : Matrix (ι × ι) (ι × ι) ℂ)
        + (((swapOp * X).trace - X.trace / (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1)) •
          swapOp := by
  have hF : Continuous fun U : UGι ι => twirl2op_kk U * X * (twirl2op_kk U)ᴴ := twirl2op_continuous_kk_conj X
  change (Matrix.of fun p q => ∫ U : UGι ι, (twirl2op_kk U * X * (twirl2op_kk U)ᴴ) p q ∂haarι ι) = _
  set T : Matrix (ι × ι) (ι × ι) ℂ :=
    Matrix.of fun p q => ∫ U : UGι ι, (twirl2op_kk U * X * (twirl2op_kk U)ᴴ) p q ∂haarι ι with hT
  -- `T` is `V ⊗ V`-invariant
  have hinv : ∀ V : UGι ι, ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ)) * T *
      ((V : Matrix ι ι ℂ) ⊗ₖ (V : Matrix ι ι ℂ))ᴴ = T := fun V =>
    integral_conj_invariantι (fun U => twirl2op_kk U * X * (twirl2op_kk U)ᴴ) hF (twirl2op_kk V) V fun U => by
      simp only [twirl2op_kk_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨x, y, hxy⟩ := eq_of_invariantι T hinv hd
  -- the two trace identities
  have hT1 : T.trace = X.trace := by
    rw [hT, trace_integral_entrywise hF]
    simp only [twirl2op_trace_kk_conj, integral_const, probReal_univ, one_smul]
  have hTS : (swapOp * T).trace = (swapOp * X).trace := by
    rw [hT, mul_integral_entrywise _ hF, trace_integral_entrywise (continuous_const.matrix_mul hF)]
    simp only [twirl2op_trace_swapOp_mul_kk_conj, integral_const, probReal_univ, one_smul]
  have hd0 : (Fintype.card ι : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have htr1 : (1 : Matrix (ι × ι) (ι × ι) ℂ).trace = (Fintype.card ι : ℂ) ^ 2 := by
    simp [Matrix.trace_one, Fintype.card_prod]; ring
  rw [hxy] at hT1 hTS
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, twirl2op_trace_swapOp, smul_eq_mul,
    smul_eq_mul] at hT1
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, twirl2op_swapOp_mul_self,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, twirl2op_trace_swapOp, htr1, smul_eq_mul,
    smul_eq_mul] at hTS
  have hx : x = (X.trace - (swapOp * X).trace / (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1) := by
    rw [eq_div_iff hd1, ← hT1, ← hTS]
    field_simp
    ring
  have hy : y = ((swapOp * X).trace - X.trace / (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1) := by
    rw [eq_div_iff hd1, ← hT1, ← hTS]
    field_simp
    ring
  rw [hxy, hx, hy]

/-- **Degree-two Haar twirl in operator form** for `U(d)`, `d ≥ 2` (`twirl2_operatorι` at `ι = Fin d`). -/
theorem twirl2_operator {d : ℕ} (hd : 2 ≤ d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (Matrix.of fun p q => ∫ U : UG d,
        (((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) * X *
          ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))ᴴ) p q ∂haarU)
      = ((X.trace - (swapOp * X).trace / d) / ((d : ℂ) ^ 2 - 1)) •
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
        + (((swapOp * X).trace - X.trace / d) / ((d : ℂ) ^ 2 - 1)) • swapOp := by
  have h := twirl2_operatorι (ι := Fin d) (by rwa [Fintype.card_fin]) X
  rwa [Fintype.card_fin] at h

end Rqc
