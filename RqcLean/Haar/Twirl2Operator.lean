import RqcLean.Haar.Twirl2
import RqcLean.Haar.Commutant
import RqcLean.Haar.Conj

/-!
# The degree-two Haar twirl in operator form

For an **arbitrary** operator `X` on `ℂ^d ⊗ ℂ^d` and `d ≥ 2`,
`∫ (U ⊗ U) X (U ⊗ U)† dU = a • 1 + b • swapOp`,
`a = (tr X − tr(swapOp · X)/d)/(d²−1)`, `b = (tr(swapOp · X) − tr X/d)/(d²−1)`
(`twirl2_operator`).  The proof is the commutant argument: the integral is `V ⊗ V`-invariant, hence
`x • 1 + y • swapOp` by `eq_of_invariant`; the two numbers `x, y` are then read off from
`tr T = tr X` and `tr(swapOp · T) = tr(swapOp · X)` (both are conjugation invariants because
`swapOp` commutes with `U ⊗ U`).

The integral is written as an explicit entrywise integral `Matrix.of fun p q => ∫ U, … p q ∂haarU`
(the form used by `integral_conj_invariant` and `twirl2g`), because `mint` is only defined for
matrices indexed by `Fin d`, while `X` lives on `Fin d × Fin d`.

## Every degree-two moment is a linear function of one twirl

A degree-`(2,2)` moment of a Haar unitary is `∫ U_{ij} U_{kl} conj(U_{mn}) conj(U_{pq}) dU`.
With the matrix unit `E = E_{(j,l),(n,q)}` on `ℂ^d ⊗ ℂ^d` one has
`((U ⊗ U) E (U ⊗ U)†) (i,k) (m,p) = U_{ij} U_{kl} conj(U_{mn}) conj(U_{pq})`,
so every such moment is an entry of `twirl2_operator`'s left-hand side for a suitable `X`.  Since the
right-hand side depends on `X` only through the two linear functionals `X ↦ tr X` and
`X ↦ tr(swapOp · X)`, every degree-two moment is an explicit linear function of `X`.  Mixed products
`(U A U†) ⊗ (U B U†)` are the case `X = A ⊗ B` (`twirl2g_eq_of_operator`, recovering `twirl2g_eq`),
and for traceless `C` the twirl of `C ⊗ C` collapses to a single multiple of `swapOp − 1/d`
(`twirl2_traceless`).
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc

variable {d : ℕ}

/-! ## The swap operator -/

section swap

theorem twirl2op_swapOp_mul_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p q : Fin d × Fin d) :
    (swapOp (d := d) * M) p q = M (p.2, p.1) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.2, p.1)]
  · simp [swapOp]
  · intro r _ hr
    have : ¬ (p.1 = r.2 ∧ p.2 = r.1) := by
      intro h; apply hr; ext <;> simp [h.1, h.2]
    simp [swapOp, this]
  · simp

theorem twirl2op_mul_swapOp_apply (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p q : Fin d × Fin d) :
    (M * swapOp (d := d)) p q = M p (q.2, q.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (q.2, q.1)]
  · simp [swapOp]
  · intro r _ hr
    have : ¬ (r.1 = q.2 ∧ r.2 = q.1) := by
      intro h; apply hr; ext <;> simp [h.1, h.2]
    simp [swapOp, this]
  · simp

theorem twirl2op_swapOp_mul_self :
    swapOp (d := d) * swapOp = (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  ext p q
  rw [twirl2op_swapOp_mul_apply]
  simp only [swapOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · have : ¬ (p.2 = q.2 ∧ p.1 = q.1) := fun hh => h (Prod.ext hh.2 hh.1)
    simp [h, this]

theorem twirl2op_trace_swapOp : (swapOp (d := d)).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapOp, Matrix.of_apply, Fintype.sum_prod_type]
  have hab : ∀ a b : Fin d, (a = b ∧ b = a) ↔ a = b := fun a b => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
  simp only [hab, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- the swap operator exchanges the two tensor factors -/
theorem twirl2op_swapOp_mul_kronecker (A B : Matrix (Fin d) (Fin d) ℂ) :
    swapOp * (A ⊗ₖ B) = (B ⊗ₖ A) * swapOp := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [twirl2op_swapOp_mul_apply, twirl2op_mul_swapOp_apply]
  simp only [Matrix.kronecker_apply]
  ring

theorem twirl2op_trace_swapOp_mul_kronecker (A B : Matrix (Fin d) (Fin d) ℂ) :
    (swapOp * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag, twirl2op_swapOp_mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]

end swap

/-! ## Entrywise integrals on `Fin d × Fin d` -/

section integral

variable {ι : Type*} [Fintype ι]

theorem twirl2op_trace_integral_of (G : UG d → Matrix ι ι ℂ) (hG : Continuous G) :
    (Matrix.of fun p q => ∫ U : UG d, G U p q ∂haarU).trace = ∫ U : UG d, (G U).trace ∂haarU := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => integrable_entry G hG i i]

theorem twirl2op_mul_integral_of (A : Matrix ι ι ℂ) (G : UG d → Matrix ι ι ℂ) (hG : Continuous G) :
    A * (Matrix.of fun p q => ∫ U : UG d, G U p q ∂haarU)
      = Matrix.of fun p q => ∫ U : UG d, (A * G U) p q ∂haarU := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun k _ => (integrable_entry G hG k j).const_mul _]
  exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm

end integral

/-! ## `U ⊗ U` -/

/-- `U ⊗ U` as an operator on `ℂ^d ⊗ ℂ^d` (helper abbreviation for `twirl2_operator`). -/
abbrev twirl2op_kk (U : UG d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)

theorem twirl2op_continuous_kk : Continuous fun U : UG d => twirl2op_kk U := by
  refine continuous_matrix fun p q => ?_
  exact (continuous_coe.matrix_elem _ _).mul (continuous_coe.matrix_elem _ _)

theorem twirl2op_kk_mul (V U : UG d) : twirl2op_kk (V * U) = twirl2op_kk V * twirl2op_kk U := by
  simp only [twirl2op_kk, Submonoid.coe_mul, Matrix.mul_kronecker_mul]

theorem twirl2op_star_kk_mul_kk (U : UG d) : star (twirl2op_kk U) * twirl2op_kk U = 1 := by
  simp only [twirl2op_kk]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_kronecker_one]

theorem twirl2op_continuous_kk_conj (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Continuous fun U : UG d => twirl2op_kk U * X * star (twirl2op_kk U) :=
  (twirl2op_continuous_kk.matrix_mul continuous_const).matrix_mul twirl2op_continuous_kk.matrix_conjTranspose

theorem twirl2op_swapOp_mul_kk (U : UG d) : swapOp * twirl2op_kk U = twirl2op_kk U * swapOp := by
  simp only [twirl2op_kk, twirl2op_swapOp_mul_kronecker]

theorem twirl2op_trace_swapOp_mul_kk_conj (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (U : UG d) :
    (swapOp * (twirl2op_kk U * X * star (twirl2op_kk U))).trace = (swapOp * X).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, twirl2op_swapOp_mul_kk, Matrix.mul_assoc (twirl2op_kk U) swapOp X,
    Matrix.trace_mul_cycle, twirl2op_star_kk_mul_kk, Matrix.one_mul]

theorem twirl2op_trace_kk_conj (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (U : UG d) :
    (twirl2op_kk U * X * star (twirl2op_kk U)).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, twirl2op_star_kk_mul_kk, Matrix.one_mul]

/-! ## The operator form of the degree-two twirl -/

/-- **Degree-two Haar twirl in operator form.** For every operator `X` on `ℂ^d ⊗ ℂ^d` (`d ≥ 2`),
`∫ (U ⊗ U) X (U ⊗ U)† dU = a • 1 + b • swapOp` with
`a = (tr X − tr(swapOp · X)/d)/(d²−1)` and `b = (tr(swapOp · X) − tr X/d)/(d²−1)`;
the integral is entrywise over the Haar probability measure `haarU`. -/
theorem twirl2_operator (hd : 2 ≤ d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (Matrix.of fun p q => ∫ U : UG d,
        (((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) * X *
          star ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))) p q ∂haarU)
      = ((X.trace - (swapOp * X).trace / d) / ((d : ℂ) ^ 2 - 1)) •
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
        + (((swapOp * X).trace - X.trace / d) / ((d : ℂ) ^ 2 - 1)) • swapOp := by
  have hF : Continuous fun U : UG d => twirl2op_kk U * X * star (twirl2op_kk U) := twirl2op_continuous_kk_conj X
  change (Matrix.of fun p q => ∫ U : UG d, (twirl2op_kk U * X * star (twirl2op_kk U)) p q ∂haarU) = _
  set T : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of fun p q => ∫ U : UG d, (twirl2op_kk U * X * star (twirl2op_kk U)) p q ∂haarU with hT
  -- `T` is `V ⊗ V`-invariant
  have hinv : ∀ V : UG d, ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) * T *
      star ((V : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (V : Matrix (Fin d) (Fin d) ℂ)) = T := fun V =>
    integral_conj_invariant (fun U => twirl2op_kk U * X * star (twirl2op_kk U)) hF (twirl2op_kk V) V fun U => by
      simp only [twirl2op_kk_mul, star_mul, Matrix.mul_assoc]
  obtain ⟨x, y, hxy⟩ := eq_of_invariant T hinv hd
  -- the two trace identities
  have hT1 : T.trace = X.trace := by
    rw [hT, twirl2op_trace_integral_of _ hF]
    simp only [twirl2op_trace_kk_conj, integral_const, probReal_univ, one_smul]
  have hTS : (swapOp * T).trace = (swapOp * X).trace := by
    rw [hT, twirl2op_mul_integral_of _ _ hF, twirl2op_trace_integral_of _ (continuous_const.matrix_mul hF)]
    simp only [twirl2op_trace_swapOp_mul_kk_conj, integral_const, probReal_univ, one_smul]
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have htr1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = (d : ℂ) ^ 2 := by
    simp [Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]; ring
  rw [hxy] at hT1 hTS
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, twirl2op_trace_swapOp, smul_eq_mul,
    smul_eq_mul] at hT1
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, twirl2op_swapOp_mul_self,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, twirl2op_trace_swapOp, htr1, smul_eq_mul,
    smul_eq_mul] at hTS
  have hx : x = (X.trace - (swapOp * X).trace / d) / ((d : ℂ) ^ 2 - 1) := by
    rw [eq_div_iff hd1, ← hT1, ← hTS]
    field_simp
    ring
  have hy : y = ((swapOp * X).trace - X.trace / d) / ((d : ℂ) ^ 2 - 1) := by
    rw [eq_div_iff hd1, ← hT1, ← hTS]
    field_simp
    ring
  rw [hxy, hx, hy]

/-- **The mixed twirl `twirl2g` is the product case of `twirl2_operator`** (`X = A ⊗ B`);
same statement as `twirl2g_eq`. -/
theorem twirl2g_eq_of_operator (A B : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) :
    twirl2g A B = ((d * (A.trace * B.trace) - (A * B).trace) / (d * (d ^ 2 - 1))) • (1 : Matrix _ _ ℂ)
      + ((d * (A * B).trace - A.trace * B.trace) / (d * (d ^ 2 - 1))) • swapOp := by
  have hpt : ∀ U : UG d, cj U A ⊗ₖ cj U B = twirl2op_kk U * (A ⊗ₖ B) * star (twirl2op_kk U) := by
    intro U
    simp only [cj, twirl2op_kk, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]
  have h := twirl2_operator hd (A ⊗ₖ B)
  have h2 : twirl2g A B = Matrix.of fun p q => ∫ U : UG d, (twirl2op_kk U * (A ⊗ₖ B) * star (twirl2op_kk U)) p q ∂haarU := by
    unfold twirl2g
    simp only [hpt]
  rw [h2]
  change (Matrix.of fun p q => ∫ U : UG d,
      (((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) * (A ⊗ₖ B) *
        star ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))) p q ∂haarU) = _
  rw [h, Matrix.trace_kronecker, twirl2op_trace_swapOp_mul_kronecker]
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have e1 : (A.trace * B.trace - (A * B).trace / d) / ((d : ℂ) ^ 2 - 1)
      = (d * (A.trace * B.trace) - (A * B).trace) / (d * (d ^ 2 - 1)) := by
    field_simp
  have e2 : ((A * B).trace - A.trace * B.trace / d) / ((d : ℂ) ^ 2 - 1)
      = (d * (A * B).trace - A.trace * B.trace) / (d * (d ^ 2 - 1)) := by
    field_simp
  rw [e1, e2]

/-- **Traceless corollary.** If `tr C = 0` then the degree-two twirl of `C ⊗ C` is
`(tr(C²)/(d²−1)) • (swapOp − (1/d) • 1)`. -/
theorem twirl2_traceless (C : Matrix (Fin d) (Fin d) ℂ) (hd : 2 ≤ d) (hC : C.trace = 0) :
    twirl2 C = ((C * C).trace / ((d : ℂ) ^ 2 - 1)) •
      (swapOp - ((1 : ℂ) / d) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) := by
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  have e1 : ((d : ℂ) * (0 * 0) - (C * C).trace) / (d * (d ^ 2 - 1))
      = -((C * C).trace / ((d : ℂ) ^ 2 - 1) * (1 / d)) := by
    field_simp
    ring
  have e2 : ((d : ℂ) * (C * C).trace - 0 * 0) / (d * (d ^ 2 - 1))
      = (C * C).trace / ((d : ℂ) ^ 2 - 1) := by
    field_simp
    ring
  rw [twirl2_eq_twirl2g, twirl2g_eq_of_operator C C hd, hC, smul_sub, smul_smul, e1, e2, neg_smul]
  abel

end Rqc
