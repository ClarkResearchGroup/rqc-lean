import RqcLean.Haar.Twirl1
import RqcLean.Haar.Conj
import RqcLean.Haar.Commutant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The degree-two Haar twirl

Master statement (product form): for all `A B`, `d ≥ 2`,
`∫ (U A U†) ⊗ (U B U†) dU = x·1 + y·swapOp` with `x = (d trA trB − tr AB)/(d(d²−1))`,
`y = (d tr AB − trA trB)/(d(d²−1))` (`twirl2g_eq`; `twirl2_eq` is the case `B = A`).
All trace formulas are corollaries:

* `U†PU` convention: `integral_trace_XPYQ` (`E tr(X U†PU Y U†QU)`), `integral_trace_mul_trace`
  (`E tr(X U†PU) tr(Y U†QU)`), and the one-line cases `integral_trace_conj_sq` (`E tr(A U†XU)²`),
  `integral_trace_conj_AVAV` (`E tr(A V A V)`, `V = U†XU`);
* real/Hermitian form: `integral_trace_conj_sq_real`;
* `U C U†` convention (`cp C U`): `int_cp_AVAV`, `int_cp_lin`, and the real traces `t1 t2 t3` of the
  entropy increment with their means `int_t1`, `int_t2_sq`, `int_a_sq`, `int_t3` (traceless Hermitian `C`).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc

variable {d : ℕ}

/-! ## The mixed degree-two twirl -/

/-- the mixed degree-two twirl `∫ (U A U†) ⊗ (U B U†) dU`, entrywise -/
def twirl2g (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∫ U : UG d, (cj U A ⊗ₖ cj U B) p q ∂haarU

theorem continuous_kron (A B : Matrix (Fin d) (Fin d) ℂ) :
    Continuous fun U : UG d => cj U A ⊗ₖ cj U B := by
  refine continuous_matrix fun p q => ?_
  show Continuous fun U : UG d => cj U A p.1 q.1 * cj U B p.2 q.2
  exact ((continuous_conj A).matrix_elem _ _).mul ((continuous_conj B).matrix_elem _ _)

/-- invariance of the mixed degree-two twirl under `V ⊗ V` -/
theorem twirl2g_conj_invariant (A B : Matrix (Fin d) (Fin d) ℂ) (V : UG d) :
    ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * twirl2g A B *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = twirl2g A B := by
  unfold twirl2g
  refine integral_conj_invariant (fun U => cj U A ⊗ₖ cj U B) (continuous_kron A B) _ V fun U => ?_
  simp only [cj, Submonoid.coe_mul, star_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]

theorem trace_twirl2g (A B : Matrix (Fin d) (Fin d) ℂ) : (twirl2g A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, twirl2g, Matrix.of_apply]
  rw [← integral_finsetSum _ (fun p _ => integrable_entry _ (continuous_kron A B) p p)]
  have : ∀ U : UG d, ∑ p : Fin d × Fin d, (cj U A ⊗ₖ cj U B) p p = A.trace * B.trace := by
    intro U
    have h := Matrix.trace_kronecker (cj U A) (cj U B)
    simp only [Matrix.trace, Matrix.diag] at h
    rw [h]
    have hA : ∑ i, cj U A i i = A.trace := trace_cj U A
    have hB : ∑ i, cj U B i i = B.trace := trace_cj U B
    rw [hA, hB]
  simp only [this, integral_const, probReal_univ, one_smul]
  rfl

theorem trace_twirl2g_swap (A B : Matrix (Fin d) (Fin d) ℂ) :
    (twirl2g A B * swapOp).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, twirl2g, Matrix.of_apply, swapOp]
  have hS : ∀ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      (∫ U : UG d, (cj U A ⊗ₖ cj U B) p q ∂haarU) * (if q.1 = p.2 ∧ q.2 = p.1 then (1:ℂ) else 0)
      = ∫ U : UG d, (cj U A ⊗ₖ cj U B) p (p.2, p.1) ∂haarU := by
    intro p
    rw [Finset.sum_eq_single (p.2, p.1)]
    · simp
    · intro q _ hq
      have : ¬ (q.1 = p.2 ∧ q.2 = p.1) := by
        intro hq'; apply hq; ext <;> simp [hq'.1, hq'.2]
      simp [this]
    · simp
  simp only [hS]
  rw [← integral_finsetSum _ (fun p _ => integrable_entry _ (continuous_kron A B) p (p.2, p.1))]
  have : ∀ U : UG d, ∑ p : Fin d × Fin d, (cj U A ⊗ₖ cj U B) p (p.2, p.1) = (A * B).trace := by
    intro U
    have h2 : (cj U A * cj U B).trace = (A * B).trace := by rw [cj_mul, trace_cj]
    rw [← h2]
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [this, integral_const, probReal_univ, one_smul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem natCast_ne_zero_of_two_le (hd : 2 ≤ d) : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)

theorem natCast_sq_sub_one_ne_zero (hd : 2 ≤ d) : (d : ℂ) ^ 2 - 1 ≠ 0 := by
  intro h0
  have : ((d : ℝ) ^ 2 - 1 : ℝ) = 0 := by exact_mod_cast h0
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- **Mixed degree-two twirling identity.** `∫ (UAU†) ⊗ (UBU†) dU = x·1 + y·SWAP`,
`x = (d trA trB − tr AB)/(d(d²−1))`, `y = (d tr AB − trA trB)/(d(d²−1))`. -/
theorem twirl2g_eq (A B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    twirl2g A B = ((d * (A.trace * B.trace) - (A * B).trace) / (d * (d ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
      + ((d * (A * B).trace - A.trace * B.trace) / (d * (d ^ 2 - 1))) • swapOp := by
  obtain ⟨x, y, hxy⟩ := eq_of_invariant (twirl2g A B) (twirl2g_conj_invariant A B) hd
  have hd' : (d : ℂ) * (d ^ 2 - 1) ≠ 0 := mul_ne_zero (natCast_ne_zero_of_two_le hd) (natCast_sq_sub_one_ne_zero hd)
  have htr1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = (d : ℂ) ^ 2 := by
    simp [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; ring
  have htrS : (swapOp (d := d)).trace = (d : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
    have hab : ∀ a b : Fin d, (a = b ∧ b = a) ↔ a = b := fun a b => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
    simp only [hab, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hSS : swapOp (d := d) * swapOp = (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq]
    simp [ite_and, Finset.sum_ite_eq']
  have hT1 := trace_twirl2g A B
  have hTS := trace_twirl2g_swap A B
  rw [hxy] at hT1 hTS
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htrS, smul_eq_mul, smul_eq_mul] at hT1
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hSS, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, htrS, htr1, smul_eq_mul, smul_eq_mul] at hTS
  have hx : x = (d * (A.trace * B.trace) - (A * B).trace) / (d * (d ^ 2 - 1)) := by
    rw [eq_div_iff hd']
    linear_combination (d : ℂ) * hT1 - hTS
  have hy : y = (d * (A * B).trace - A.trace * B.trace) / (d * (d ^ 2 - 1)) := by
    rw [eq_div_iff hd']
    linear_combination (d : ℂ) * hTS - hT1
  rw [hxy, hx, hy]

/-- the degree-two twirl `∫ (U X U†) ⊗ (U X U†) dU`, entrywise (the diagonal case `B = A` of `twirl2g`) -/
def twirl2 (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => ∫ U : UG d, (cj U X ⊗ₖ cj U X) p q ∂haarU

theorem twirl2_eq_twirl2g (X : Matrix (Fin d) (Fin d) ℂ) : twirl2 X = twirl2g X X := rfl

/-- **Degree-two twirling identity.** `∫ (UXU†) ⊗ (UXU†) dU = x·1 + y·SWAP` with
`x = (d (tr X)² − tr X²)/(d(d²−1))`, `y = (d tr X² − (tr X)²)/(d(d²−1))`. -/
theorem twirl2_eq (X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    twirl2 X = ((d * X.trace ^ 2 - (X * X).trace) / (d * (d ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
      + ((d * (X * X).trace - X.trace ^ 2) / (d * (d ^ 2 - 1))) • swapOp := by
  rw [twirl2_eq_twirl2g, twirl2g_eq X X hd]
  simp only [sq]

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
    (X * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
        * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          (cj U X ⊗ₖ cj U Y) p q * (P q.1 p.2 * Q q.2 p.1) := by
  have h1 : (X * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
        * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ((cj U X * P) * (cj U Y * Q)).trace := by
    rw [show X * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
          * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))
        = (X * star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ) * Y
          * star (U : Matrix (Fin d) (Fin d) ℂ) * Q) * (U : Matrix (Fin d) (Fin d) ℂ) by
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

/-- **Lemma 1, first formula.** `E tr(X V Y W)` with `V = U†PU`, `W = U†QU`. -/
theorem integral_trace_XPYQ (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ)) * Y
        * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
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
    (X * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      * (Y * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
      = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          (cj U X ⊗ₖ cj U Y) p q * (P q.1 p.1 * Q q.2 p.2) := by
  have h1 : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (M * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, cj U M i j * P j i := by
    intro M
    rw [show M * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))
        = (M * star (U : Matrix (Fin d) (Fin d) ℂ) * P) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (M * star (U : Matrix (Fin d) (Fin d) ℂ) * P)
        = (cj U M) * P by simp only [cj, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h2 : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      (M * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        = ∑ i, ∑ j, cj U M i j * Q j i := by
    intro M
    rw [show M * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))
        = (M * star (U : Matrix (Fin d) (Fin d) ℂ) * Q) * (U : Matrix (Fin d) (Fin d) ℂ) by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show (U : Matrix (Fin d) (Fin d) ℂ) * (M * star (U : Matrix (Fin d) (Fin d) ℂ) * Q)
        = (cj U M) * Q by simp only [cj, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Lemma 1, second formula.** `E tr(X U†PU) tr(Y U†QU)`. -/
theorem integral_trace_mul_trace (X Y P Q : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (X * (star (U : Matrix (Fin d) (Fin d) ℂ) * P * (U : Matrix (Fin d) (Fin d) ℂ))).trace
        * (Y * (star (U : Matrix (Fin d) (Fin d) ℂ) * Q * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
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

/-! ## One-line corollaries: the same-matrix cases -/

/-- `E_U tr(A U† X U)² = x_A (tr X)² + y_A tr X²` (Weingarten coefficients of `A`): the case
`(X, Y, P, Q) = (A, A, X, X)` of `integral_trace_mul_trace`. -/
theorem integral_trace_conj_sq (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * X.trace ^ 2
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * (X * X).trace := by
  have e : ∀ U : UG d,
      (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2
        = (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace
          * (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    fun U => sq _
  simp_rw [e]
  rw [integral_trace_mul_trace A A X X hd]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-- `E_U tr(A V A V)`, `V = U† X U`: the case `(X, Y, P, Q) = (A, A, X, X)` of `integral_trace_XPYQ`. -/
theorem integral_trace_conj_AVAV (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))
        * A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂haarU
      = ((d * A.trace ^ 2 - (A * A).trace) / (d * (d ^ 2 - 1))) * (X * X).trace
        + ((d * (A * A).trace - A.trace ^ 2) / (d * (d ^ 2 - 1))) * X.trace ^ 2 := by
  rw [integral_trace_XPYQ A A X X hd]
  have h1 := natCast_ne_zero_of_two_le hd
  have h2 := natCast_sq_sub_one_ne_zero hd
  field_simp
  ring

/-! ## Real/Hermitian form -/

theorem integral_trace_conj_sq_real (Φ H : Matrix (Fin d) (Fin d) ℂ)
    (hΦ : Φ.IsHermitian) (hH : H.IsHermitian)
    (h0 : Φ.trace = 0) (hd : 2 ≤ d) :
    ∫ Q : UG d, ((Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H * star (Q : Matrix (Fin d) (Fin d) ℂ))).trace.re) ^ 2
        ∂haarU
      = (Φ * Φ).trace.re * ((H * H).trace.re - H.trace.re ^ 2 / d) / ((d : ℝ) ^ 2 - 1) := by
  -- the trace of a product of two Hermitian matrices is real
  have hreal : ∀ A B : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → B.IsHermitian →
      (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := fun A B hA hB => by
    have h : star (A * B).trace = (A * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.mp h)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd2 : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
    have : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    linarith
  have h := integral_trace_conj_sq Φ H hd
  rw [← integral_inv_eq_self (fun U : UG d => (Φ * (star (U : Matrix (Fin d) (Fin d) ℂ) * H *
    (U : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2)] at h
  simp only [UnitaryGroup.inv_apply, star_star] at h
  have hpt : ∀ Q : UG d, (((Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H *
      star (Q : Matrix (Fin d) (Fin d) ℂ))).trace.re ^ 2 : ℝ) : ℂ)
      = (Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H * star (Q : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 := by
    intro Q
    have hM : ((Q : Matrix (Fin d) (Fin d) ℂ) * H * star (Q : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH.eq, Matrix.mul_assoc]
    rw [Complex.ofReal_pow, hreal _ _ hΦ hM]
  have hre : (((∫ Q : UG d, ((Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H *
      star (Q : Matrix (Fin d) (Fin d) ℂ))).trace.re) ^ 2 ∂haarU : ℝ)) : ℂ)
      = ∫ Q : UG d, (Φ * ((Q : Matrix (Fin d) (Fin d) ℂ) * H *
      star (Q : Matrix (Fin d) (Fin d) ℂ))).trace ^ 2 ∂haarU := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
  rw [h] at hre
  have hΦr := hreal Φ Φ hΦ hΦ
  have hHr := hreal H H hH hH
  have hHt : (((H.trace.re : ℝ)) : ℂ) = H.trace := by
    have := hreal H 1 hH Matrix.isHermitian_one
    simpa using this
  apply Complex.ofReal_injective
  rw [hre, h0]
  push_cast
  rw [hΦr, hHr, hHt]
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have h2 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hd2
  field_simp
  ring

/-! ## The `U C U†` convention (`cp C U`) and real traces of the entropy increment -/

theorem int_cp_AVAV (Γ C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    ∫ U : UG d, (Γ * cp C U * Γ * cp C U).trace ∂haarU
      = ((d * Γ.trace ^ 2 - (Γ * Γ).trace) / (d * (d ^ 2 - 1))) * (C * C).trace
        + ((d * (Γ * Γ).trace - Γ.trace ^ 2) / (d * (d ^ 2 - 1))) * C.trace ^ 2 := by
  have h := integral_trace_conj_AVAV Γ C hd
  rw [← integral_inv_eq_self (fun U : UG d => (Γ * (star (U : Matrix (Fin d) (Fin d) ℂ) * C * (U : Matrix (Fin d) (Fin d) ℂ)) * Γ *
    (star (U : Matrix (Fin d) (Fin d) ℂ) * C * (U : Matrix (Fin d) (Fin d) ℂ))).trace)] at h
  simpa [UnitaryGroup.inv_apply, star_star, cp] using h

theorem int_cp_lin (A X : Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) :
    ∫ U : UG d, (A * cp X U).trace ∂haarU = A.trace * X.trace / d := by
  have h := integral_trace_conj A X hd
  rw [← integral_inv_eq_self (fun U : UG d => (A * (star (U : Matrix (Fin d) (Fin d) ℂ) * X * (U : Matrix (Fin d) (Fin d) ℂ))).trace)] at h
  simpa [UnitaryGroup.inv_apply, star_star, cp] using h

theorem sq_sub_one_ne_zero_real (hd : 2 ≤ d) : ((d : ℝ) ^ 2 - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- `t1 = tr(Γ C′ Γ C′)` (real part) -/
def t1 (Γ C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : ℝ := (Γ * cp C U * Γ * cp C U).trace.re
/-- `t2 = tr(Y C′)` (real part) -/
def t2 (Y C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : ℝ := (Y * cp C U).trace.re
/-- `t3 = tr(Γ C′²)` (real part) -/
def t3 (Γ C : Matrix (Fin d) (Fin d) ℂ) (U : UG d) : ℝ := (Γ * cp C U * cp C U).trace.re

theorem continuous_t1 (Γ C : Matrix (Fin d) (Fin d) ℂ) : Continuous (t1 (d := d) Γ C) :=
  continuous_re_trace_of_continuous _ (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
    continuous_const).matrix_mul (continuous_cp C))

theorem continuous_t2 (Y C : Matrix (Fin d) (Fin d) ℂ) : Continuous (t2 (d := d) Y C) :=
  continuous_re_trace_of_continuous _ (continuous_const.matrix_mul (continuous_cp C))

theorem continuous_t3 (Γ C : Matrix (Fin d) (Fin d) ℂ) : Continuous (t3 (d := d) Γ C) :=
  continuous_re_trace_of_continuous _ ((continuous_const.matrix_mul (continuous_cp C)).matrix_mul (continuous_cp C))

theorem int_t1 (Γ C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hΓ1 : Γ.trace = 1) (hC0 : C.trace = 0) (q p₂ : ℝ)
    (hq : (Γ * Γ).trace = q) (hp : (C * C).trace = p₂) :
    ∫ U, t1 Γ C U ∂haarU = p₂ / ((d : ℝ) ^ 2 - 1) * (1 - q / d) := by
  have hc : Continuous fun U : UG d => (Γ * cp C U * Γ * cp C U).trace :=
    (((continuous_const.matrix_mul (continuous_cp C)).matrix_mul
      continuous_const).matrix_mul (continuous_cp C)).matrix_trace
  have h := integral_re_haarU hc
  unfold t1
  rw [h, int_cp_AVAV Γ C hd, hΓ1, hq, hp, hC0]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd2 : ((d : ℝ) ^ 2 - 1) ≠ 0 := sq_sub_one_ne_zero_real hd
  have hd1 : ((d : ℂ) ^ 2 - 1) ≠ 0 := by exact_mod_cast hd2
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have : ((d * (1:ℂ) ^ 2 - (q:ℂ)) / (d * (d ^ 2 - 1)) * (p₂:ℂ) +
      (d * (q:ℂ) - 1 ^ 2) / (d * (d ^ 2 - 1)) * 0 ^ 2)
      = ((p₂ / ((d : ℝ) ^ 2 - 1) * (1 - q / d) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [this, Complex.ofReal_re]

theorem int_t2_sq (Y C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hY : Y.IsHermitian) (hC : C.IsHermitian)
    (hY0 : Y.trace = 0) (hC0 : C.trace = 0) (G p₂ : ℝ)
    (hG : (Y * Y).trace = G) (hp : (C * C).trace = p₂) :
    ∫ U, t2 Y C U ^ 2 ∂haarU = G * p₂ / ((d : ℝ) ^ 2 - 1) := by
  have h := integral_trace_conj_sq_real Y C hY hC hY0 hd
  have e1 : (Y * Y).trace.re = G := by rw [hG]; simp
  have e2 : (C * C).trace.re = p₂ := by rw [hp]; simp
  rw [e1, e2, hC0] at h
  simpa [t2, cp] using h

theorem herm_shift (Γ : Matrix (Fin d) (Fin d) ℂ) (hΓ : Γ.IsHermitian) (c : ℝ) :
    (Γ - ((c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
  refine hΓ.sub ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

theorem int_a_sq (Γ C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hΓ : Γ.IsHermitian) (hC : C.IsHermitian)
    (hΓ1 : Γ.trace = 1) (hC0 : C.trace = 0) (q p₂ : ℝ)
    (hq : (Γ * Γ).trace = q) (hp : (C * C).trace = p₂) :
    ∫ U, t2 Γ C U ^ 2 ∂haarU = (q - 1 / d) * p₂ / ((d : ℝ) ^ 2 - 1) := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  set Φ : Matrix (Fin d) (Fin d) ℂ := Γ - (((1 / d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) with hΦ
  have hpt : ∀ U : UG d, t2 Φ C U = t2 Γ C U := by
    intro U
    simp only [t2, hΦ, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, trace_cp, hC0]
    simp
  have hΦ0 : Φ.trace = 0 := by
    simp only [hΦ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hΓ1]
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp
    rw [inv_mul_cancel₀ hdc]; ring
  have hΦΦ : (Φ * Φ).trace = ((q - 1 / d : ℝ) : ℂ) := by
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    simp only [hΦ, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hΓ1, hq]
    push_cast
    simp only [smul_eq_mul, Fintype.card_fin, mul_one]
    field_simp
    ring
  have h := int_t2_sq Φ C hd (herm_shift Γ hΓ _) hC hΦ0 hC0 (q - 1 / d) p₂ hΦΦ hp
  simp_rw [hpt] at h
  rw [h]

theorem int_t3 (Γ C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hΓ1 : Γ.trace = 1) (p₂ : ℝ) (hp : (C * C).trace = p₂) :
    ∫ U, t3 Γ C U ∂haarU = p₂ / d := by
  have hc : Continuous fun U : UG d => (Γ * cp (C * C) U).trace :=
    (continuous_const.matrix_mul (continuous_cp _)).matrix_trace
  have hpt : ∀ U : UG d, t3 Γ C U = (Γ * cp (C * C) U).trace.re := by
    intro U; simp only [t3, Matrix.mul_assoc, cp_mul_cp]
  simp_rw [hpt]
  rw [integral_re_haarU hc, int_cp_lin Γ (C * C) (by omega), hΓ1, hp]
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have : (1 * (p₂ : ℂ) / d) = ((p₂ / d : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

open scoped ComplexOrder in
theorem trace_herm_sq_re_nonneg (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.IsHermitian) : 0 ≤ (Z * Z).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
  rw [hZ.eq] at h
  exact (Complex.nonneg_iff.mp h).1

open scoped ComplexOrder in
theorem trace_mul_conjTranspose_re_nonneg (X : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ (X * Xᴴ).trace.re := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

theorem t1_nonneg (M C : Matrix (Fin d) (Fin d) ℂ) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ t1 (Mᴴ * M) C U := by
  have hH := cp_herm hC U
  set Z : Matrix (Fin d) (Fin d) ℂ := M * cp C U * Mᴴ with hZ
  have hZh : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have : (Mᴴ * M * cp C U * (Mᴴ * M) * cp C U).trace = (Z * Z).trace := by
    calc (Mᴴ * M * cp C U * (Mᴴ * M) * cp C U).trace
        = (Mᴴ * (M * cp C U * (Mᴴ * M) * cp C U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * cp C U * (Mᴴ * M) * cp C U) * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Z).trace := by simp only [hZ, Matrix.mul_assoc]
  unfold t1
  rw [this]
  exact trace_herm_sq_re_nonneg Z hZh

theorem t3_nonneg (M C : Matrix (Fin d) (Fin d) ℂ) (hC : C.IsHermitian) (U : UG d) :
    0 ≤ t3 (Mᴴ * M) C U := by
  have hH := cp_herm hC U
  have : (Mᴴ * M * cp C U * cp C U).trace = ((M * cp C U) * (M * cp C U)ᴴ).trace := by
    calc (Mᴴ * M * cp C U * cp C U).trace
        = (Mᴴ * (M * cp C U * cp C U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * cp C U * cp C U) * Mᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by
        rw [Matrix.conjTranspose_mul, hH.eq]
        simp only [Matrix.mul_assoc]
  unfold t3
  rw [this]
  exact trace_mul_conjTranspose_re_nonneg _

end Rqc
