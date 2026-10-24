import RqcLean.Haar.Index
import RqcLean.Haar.Twirl1
import RqcLean.Haar.Conj
import RqcLean.Haar.Commutant
import RqcLean.Haar.Twirl2Operator
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The degree-two Haar twirl

Master statement (product form): for all `A B`, `d ≥ 2`,
`∫ (U A U†) ⊗ (U B U†) dU = x·1 + y·swapOp` with `x = (d trA trB − tr AB)/(d(d²−1))`,
`y = (d tr AB − trA trB)/(d(d²−1))` (`twirl2g_eq`, the case `X = A ⊗ B` of the operator form `twirl2_operator`;
`twirl2_eq` is the case `B = A`, `twirl2_traceless` the traceless case).  These four are the `Fin d` forms of the
statements for an arbitrary finite index type `ι` with `d = card ι` (`twirl2gι_eq`, `twirl2ι_eq`,
`twirl2ι_traceless` for `twirl2gι`, `twirl2ι`, which are `twirl2g`, `twirl2` for `ι = Fin d` by `rfl`).
All trace formulas (`Fin d`) are corollaries:

* `U†PU` convention: `integral_trace_XPYQ` (`E tr(X U†PU Y U†QU)`), `integral_trace_mul_trace`
  (`E tr(X U†PU) tr(Y U†QU)`), and the one-line cases `integral_trace_conj_sq` (`E tr(A U†XU)²`),
  `integral_trace_conj_AVAV` (`E tr(A V A V)`, `V = U†XU`);
* `U P U†` convention (by inversion invariance, `integral_cj_comp₂`): `integral_trace_cj_XPYQ`
  (`E tr(X UPU† Y UQU†)`), `integral_trace_cj_mul_trace` (`E tr(X UPU†) tr(Y UQU†)`).

The real/Hermitian forms are in `RqcLean.Haar.Twirl2Real`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc

variable {d : ℕ}

/-! ## The mixed degree-two twirl for any index type -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- the mixed degree-two twirl `∫ (U A U†) ⊗ (U B U†) d haarι`, entrywise (`twirl2g A B = twirl2gι (Fin d) A B`
by `rfl`) -/
def twirl2gι (A B : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => ∫ U : UGι ι, (cjι U A ⊗ₖ cjι U B) p q ∂haarι ι

theorem continuous_kron (A B : Matrix ι ι ℂ) :
    Continuous fun U : UGι ι => cjι U A ⊗ₖ cjι U B := by
  refine continuous_matrix fun p q => ?_
  show Continuous fun U : UGι ι => cjι U A p.1 q.1 * cjι U B p.2 q.2
  exact ((continuous_cjι A).matrix_elem _ _).mul ((continuous_cjι B).matrix_elem _ _)

/-- **Mixed degree-two twirling identity** for any finite index type, `n = card ι ≥ 2`:
`∫ (UAU†) ⊗ (UBU†) d haarι = x·1 + y·SWAP`, `x = (n trA trB − tr AB)/(n(n²−1))`,
`y = (n tr AB − trA trB)/(n(n²−1))`.  This is the case `X = A ⊗ B` of `twirl2_operatorι`. -/
theorem twirl2gι_eq (A B : Matrix ι ι ℂ) (hd : 2 ≤ Fintype.card ι) :
    twirl2gι ι A B
      = (((Fintype.card ι : ℂ) * (A.trace * B.trace) - (A * B).trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
        + (((Fintype.card ι : ℂ) * (A * B).trace - A.trace * B.trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • swapOp := by
  have hpt : ∀ U : UGι ι, cjι U A ⊗ₖ cjι U B = twirl2op_kk U * (A ⊗ₖ B) * (twirl2op_kk U)ᴴ := by
    intro U
    simp only [cjι, twirl2op_kk, Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]
  have h := twirl2_operatorι hd (A ⊗ₖ B)
  have h2 : twirl2gι ι A B = Matrix.of fun p q => ∫ U : UGι ι,
      (twirl2op_kk U * (A ⊗ₖ B) * (twirl2op_kk U)ᴴ) p q ∂haarι ι := by
    unfold twirl2gι
    simp only [hpt]
  rw [h2]
  change (Matrix.of fun p q => ∫ U : UGι ι,
      (((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ)) * (A ⊗ₖ B) *
        ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ))ᴴ) p q ∂haarι ι) = _
  rw [h, Matrix.trace_kronecker, twirl2op_trace_swapOp_mul_kronecker]
  have hd0 : (Fintype.card ι : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have e1 : (A.trace * B.trace - (A * B).trace / (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1)
      = ((Fintype.card ι : ℂ) * (A.trace * B.trace) - (A * B).trace)
        / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1)) := by
    field_simp
  have e2 : ((A * B).trace - A.trace * B.trace / (Fintype.card ι : ℂ)) / ((Fintype.card ι : ℂ) ^ 2 - 1)
      = ((Fintype.card ι : ℂ) * (A * B).trace - A.trace * B.trace)
        / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1)) := by
    field_simp
  rw [e1, e2]

variable (ι) in
/-- the degree-two twirl `∫ (U X U†) ⊗ (U X U†) d haarι`, entrywise (the diagonal case `B = A` of `twirl2gι`;
`twirl2 X = twirl2ι (Fin d) X` by `rfl`) -/
def twirl2ι (X : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => ∫ U : UGι ι, (cjι U X ⊗ₖ cjι U X) p q ∂haarι ι

theorem twirl2ι_eq_twirl2gι (X : Matrix ι ι ℂ) : twirl2ι ι X = twirl2gι ι X X := rfl

/-- **Degree-two twirling identity** for any finite index type, `n = card ι ≥ 2`:
`∫ (UXU†) ⊗ (UXU†) d haarι = x·1 + y·SWAP` with `x = (n (tr X)² − tr X²)/(n(n²−1))`,
`y = (n tr X² − (tr X)²)/(n(n²−1))`. -/
theorem twirl2ι_eq (X : Matrix ι ι ℂ) (hd : 2 ≤ Fintype.card ι) :
    twirl2ι ι X
      = (((Fintype.card ι : ℂ) * X.trace ^ 2 - (X * X).trace)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
        + (((Fintype.card ι : ℂ) * (X * X).trace - X.trace ^ 2)
          / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))) • swapOp := by
  rw [twirl2ι_eq_twirl2gι, twirl2gι_eq X X hd]
  simp only [sq]

/-- **Traceless corollary.** If `tr C = 0` then the degree-two twirl of `C ⊗ C` is
`(tr(C²)/(n²−1)) • (swapOp − (1/n) • 1)`, `n = card ι ≥ 2`. -/
theorem twirl2ι_traceless (C : Matrix ι ι ℂ) (hd : 2 ≤ Fintype.card ι) (hC : C.trace = 0) :
    twirl2ι ι C = ((C * C).trace / ((Fintype.card ι : ℂ) ^ 2 - 1)) •
      (swapOp - ((1 : ℂ) / (Fintype.card ι : ℂ)) • (1 : Matrix (ι × ι) (ι × ι) ℂ)) := by
  have hd0 : (Fintype.card ι : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (Fintype.card ι : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have e1 : ((Fintype.card ι : ℂ) * (0 * 0) - (C * C).trace)
        / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))
      = -((C * C).trace / ((Fintype.card ι : ℂ) ^ 2 - 1) * (1 / (Fintype.card ι : ℂ))) := by
    field_simp
    ring
  have e2 : ((Fintype.card ι : ℂ) * (C * C).trace - 0 * 0)
        / ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) ^ 2 - 1))
      = (C * C).trace / ((Fintype.card ι : ℂ) ^ 2 - 1) := by
    field_simp
    ring
  rw [twirl2ι_eq_twirl2gι, twirl2gι_eq C C hd, hC, smul_sub, smul_smul, e1, e2, neg_smul]
  abel

end Generic

/-! ## The `Fin d` forms -/

/-- the mixed degree-two twirl `∫ (U A U†) ⊗ (U B U†) dU`, entrywise -/
def twirl2g (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∫ U : UG d, (cj U A ⊗ₖ cj U B) p q ∂haarU

/-- `twirl2g` is `twirl2gι` at the index type `Fin d` -/
theorem twirl2g_eq_twirl2gι (A B : Matrix (Fin d) (Fin d) ℂ) : twirl2g A B = twirl2gι (Fin d) A B := rfl

/-- **Mixed degree-two twirling identity.** `∫ (UAU†) ⊗ (UBU†) dU = x·1 + y·SWAP`,
`x = (d trA trB − tr AB)/(d(d²−1))`, `y = (d tr AB − trA trB)/(d(d²−1))`.
This is the case `X = A ⊗ B` of `twirl2_operator`. -/
theorem twirl2g_eq (A B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    twirl2g A B = ((d * (A.trace * B.trace) - (A * B).trace) / (d * (d ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
      + ((d * (A * B).trace - A.trace * B.trace) / (d * (d ^ 2 - 1))) • swapOp := by
  have h := twirl2gι_eq (ι := Fin d) A B (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin] at h

/-- the degree-two twirl `∫ (U X U†) ⊗ (U X U†) dU`, entrywise (the diagonal case `B = A` of `twirl2g`) -/
def twirl2 (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∫ U : UG d, (cj U X ⊗ₖ cj U X) p q ∂haarU

theorem twirl2_eq_twirl2g (X : Matrix (Fin d) (Fin d) ℂ) : twirl2 X = twirl2g X X := rfl

/-- `twirl2` is `twirl2ι` at the index type `Fin d` -/
theorem twirl2_eq_twirl2ι (X : Matrix (Fin d) (Fin d) ℂ) : twirl2 X = twirl2ι (Fin d) X := rfl

/-- **Degree-two twirling identity.** `∫ (UXU†) ⊗ (UXU†) dU = x·1 + y·SWAP` with
`x = (d (tr X)² − tr X²)/(d(d²−1))`, `y = (d tr X² − (tr X)²)/(d(d²−1))`. -/
theorem twirl2_eq (X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    twirl2 X = ((d * X.trace ^ 2 - (X * X).trace) / (d * (d ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
      + ((d * (X * X).trace - X.trace ^ 2) / (d * (d ^ 2 - 1))) • swapOp := by
  rw [twirl2_eq_twirl2g, twirl2g_eq X X hd]
  simp only [sq]

/-- **Traceless corollary.** If `tr C = 0` then the degree-two twirl of `C ⊗ C` is
`(tr(C²)/(d²−1)) • (swapOp − (1/d) • 1)`. -/
theorem twirl2_traceless (C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hC : C.trace = 0) :
    twirl2 C = ((C * C).trace / ((d : ℂ) ^ 2 - 1)) •
      (swapOp - ((1 : ℂ) / d) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) := by
  have h := twirl2ι_traceless (ι := Fin d) C (by rwa [Fintype.card_fin]) hC
  rwa [Fintype.card_fin] at h

/-! ## The two master trace integrals (`U†PU` convention) -/

/-- the weight `x·1 + y·SWAP` applied to a test function `f` on pairs of index pairs -/
theorem sum_one_swap (T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (x y : ℂ)
    (hT : T = x • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + y • swapOp)
    (f : Fin d × Fin d → Fin d × Fin d → ℂ) :
    ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, T p q * f p q
      = x * ∑ p : Fin d × Fin d, f p p + y * ∑ p : Fin d × Fin d, f p (p.2, p.1) := by
  have h1 : ∀ p : Fin d × Fin d, ∑ q : Fin d × Fin d, T p q * f p q
      = x * f p p + y * f p (p.2, p.1) := by
    intro p
    simp only [hT, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc]
    congr 1
    · rw [← Finset.mul_sum]
      congr 1
      simp [Matrix.one_apply]
    · rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single (p.2, p.1)]
      · simp [swapOp]
      · intro q _ hq
        have : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
          intro hq'; apply hq; ext <;> simp [hq'.1, hq'.2]
        simp [swapOp, this]
      · simp
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- integrate a weighted sum of entries of `cj U A ⊗ cj U B` -/
theorem integral_sum_kron (A B : Matrix (Fin d) (Fin d) ℂ) (f : Fin d × Fin d → Fin d × Fin d → ℂ) :
    ∫ U : UG d, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (cj U A ⊗ₖ cj U B) p q * f p q ∂haarU
      = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, twirl2g A B p q * f p q := by
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ =>
    (integrable_entry _ (continuous_kron A B) p q).mul_const _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (integrable_entry _ (continuous_kron A B) p q).mul_const _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_mul_const]
  rfl

theorem trace_XPYQ_pt (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (U : UG d) :
    (X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
        * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          (cj U X ⊗ₖ cj U Y) p q * (P q.1 p.2 * Q q.2 p.1) := by
  have h1 : (X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
        * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ((cj U X * P) * (cj U Y * Q)).trace := by
    rw [show X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
          * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))
        = (X * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ) * Y
          * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [cj, Matrix.mul_assoc]
  rw [h1]
  generalize cj U X = a
  generalize cj U Y = b
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul_sum, Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Master formula.** `E tr(X V Y W)` with `V = U†PU`, `W = U†QU`. -/
theorem integral_trace_XPYQ (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
        * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = (X.trace * Y.trace * (P * Q).trace + (X * Y).trace * (P.trace * Q.trace)) / ((d : ℂ) ^ 2 - 1)
        - ((X * Y).trace * (P * Q).trace + X.trace * Y.trace * (P.trace * Q.trace))
          / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  simp_rw [trace_XPYQ_pt X Y P Q]
  rw [integral_sum_kron X Y (fun p q => P q.1 p.2 * Q q.2 p.1), twirl2g_eq X Y hd]
  rw [sum_one_swap _ _ _ rfl]
  have hone : ∑ p : Fin d × Fin d, P p.1 p.2 * Q p.2 p.1 = (P * Q).trace := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hswap : ∑ p : Fin d × Fin d, P p.2 p.2 * Q p.1 p.1 = P.trace * Q.trace := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
  simp only [hone, hswap]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

theorem trace_mul_trace_pt (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (U : UG d) :
    (X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      * (Y * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          (cj U X ⊗ₖ cj U Y) p q * (P q.1 p.1 * Q q.2 p.2) := by
  have h1 : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (M * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, cj U M i j * P j i := by
    intro M
    rw [show M * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ))
        = (M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P)
        = (cj U M) * P by simp only [cj, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h2 : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (M * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, cj U M i j * Q j i := by
    intro M
    rw [show M * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))
        = (M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (M * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q)
        = (cj U M) * Q by simp only [cj, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Master formula.** `E tr(X U†PU) tr(Y U†QU)`. -/
theorem integral_trace_mul_trace (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (Y * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = (((d : ℂ) * (P.trace * Q.trace) - (P * Q).trace) * (X.trace * Y.trace)
          + ((d : ℂ) * (P * Q).trace - P.trace * Q.trace) * (X * Y).trace)
        / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  simp_rw [trace_mul_trace_pt X Y P Q]
  rw [integral_sum_kron X Y (fun p q => P q.1 p.1 * Q q.2 p.2), twirl2g_eq X Y hd]
  rw [sum_one_swap _ _ _ rfl]
  have hone : ∑ p : Fin d × Fin d, P p.1 p.1 * Q p.2 p.2 = P.trace * Q.trace := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  have hswap : ∑ p : Fin d × Fin d, P p.2 p.1 * Q p.1 p.2 = (P * Q).trace := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  simp only [hone, hswap]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-! ## The master trace integrals in the `U P U†` convention -/

/-- **Master formula, `U P U†` convention.** `E tr(X · UPU† · Y · UQU†)`; the value is that of
`integral_trace_XPYQ`. -/
theorem integral_trace_cj_XPYQ (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * cj U P * Y * cj U Q).trace ∂haarU
      = (X.trace * Y.trace * (P * Q).trace + (X * Y).trace * (P.trace * Q.trace)) / ((d : ℂ) ^ 2 - 1)
        - ((X * Y).trace * (P * Q).trace + X.trace * Y.trace * (P.trace * Q.trace))
          / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  rw [integral_cj_comp₂ (fun M N => (X * M * Y * N).trace) P Q]
  exact integral_trace_XPYQ X Y P Q hd

/-- **Master formula, `U P U†` convention.** `E tr(X · UPU†) tr(Y · UQU†)`; the value is that of
`integral_trace_mul_trace`. -/
theorem integral_trace_cj_mul_trace (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * cj U P).trace * (Y * cj U Q).trace ∂haarU
      = (((d : ℂ) * (P.trace * Q.trace) - (P * Q).trace) * (X.trace * Y.trace)
          + ((d : ℂ) * (P * Q).trace - P.trace * Q.trace) * (X * Y).trace)
        / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  rw [integral_cj_comp₂ (fun M N => (X * M).trace * (Y * N).trace) P Q]
  exact integral_trace_mul_trace X Y P Q hd

/-! ## One-line corollaries: the same-matrix cases -/

/-- `E_U tr(A U† X U)² = x_A (tr X)² + y_A tr X²` (Weingarten coefficients of `A`): the case
`(X, Y, P, Q) = (A, A, X, X)` of `integral_trace_mul_trace`. -/
theorem integral_trace_conj_sq (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * X.trace ^ 2
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * (X * X).trace := by
  have e : ∀ U : UG d,
      (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2
        = (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
          * (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    fun U => sq _
  simp_rw [e]
  rw [integral_trace_mul_trace A A X X hd]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-- `E_U tr(A V A V)`, `V = U† X U`: the case `(X, Y, P, Q) = (A, A, X, X)` of `integral_trace_XPYQ`. -/
theorem integral_trace_conj_AVAV (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))
        * A * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * (X * X).trace
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * X.trace ^ 2 := by
  rw [integral_trace_XPYQ A A X X hd]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

end Rqc
