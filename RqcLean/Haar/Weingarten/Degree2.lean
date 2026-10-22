import RqcLean.Haar.Twirl2Operator
import RqcLean.Haar.Weingarten.Formula

/-!
# General Weingarten calculus: the case `k = 2` and the degree-two operator API

The degree-`k` calculus of `RqcLean/Haar/Weingarten/` works on `Idx d k = Fin k → Fin d`, while the
degree-two twirl of `RqcLean.Haar.Twirl2Operator` (`Rqc.twirl2_operator`) works on `Fin d × Fin d` with
the Kronecker square `U ⊗ₖ U` and the swap operator `Rqc.swapOp`.  This module identifies the two at
`k = 2` through the equivalence `idxTwoEquiv d : Idx d 2 ≃ Fin d × Fin d`, `i ↦ (i 0, i 1)`.

## Main results

* `idxTwoEquiv`: the equivalence `Idx d 2 ≃ Fin d × Fin d`;
* `reindex_mul_equiv`, `trace_reindex_equiv`: reindexing by an equivalence is multiplicative and
  preserves the trace (any finite index types);
* `reindex_tpow_two`: `reindex e e (tpow 2 A) = A ⊗ₖ A`, and `reindex_tpow_two_conj` for conjugation;
* `reindex_permOp_one`, `reindex_permOp_swap`: `reindex e e (permOp d 1) = 1` and
  `reindex e e (permOp d (swap 0 1)) = swapOp`;
* `reindex_twirlK_two`: `reindex e e (twirlK 2 X)` is the entrywise Haar integral
  `∫ (U ⊗ₖ U) (reindex e e X) (U ⊗ₖ U)† dU` of `twirl2_operator`;
* `twirl2_operator_of_weingarten`: the right-hand side of `Rqc.twirl2_operator` rederived from the
  Weingarten formula `twirlK_eq_sum_Wg` and the explicit `Wg d 2` (`Wg_k2_apply`).  This is a second,
  independent proof of the same statement (the commutant argument of `twirl2_operator` is not used).

Here `e` stands for `idxTwoEquiv d` and `reindex e e M` for `Matrix.reindex e e M`.
-/

open MeasureTheory Matrix
open scoped Kronecker

noncomputable section

namespace Rqc.Weingarten

variable {d : ℕ}

/-! ## The identification `Idx d 2 ≃ Fin d × Fin d` -/

/-- the equivalence `Idx d 2 ≃ Fin d × Fin d`, `i ↦ (i 0, i 1)` -/
def idxTwoEquiv (d : ℕ) : Idx d 2 ≃ Fin d × Fin d where
  toFun i := (i 0, i 1)
  invFun p := ![p.1, p.2]
  left_inv i := by
    funext m
    fin_cases m <;> rfl
  right_inv p := rfl

theorem idxTwoEquiv_apply (i : Idx d 2) : idxTwoEquiv d i = (i 0, i 1) := rfl

theorem idxTwoEquiv_symm_apply (p : Fin d × Fin d) : (idxTwoEquiv d).symm p = ![p.1, p.2] := rfl

/-! ## Generic facts about reindexing by an equivalence -/

section reindex

variable {ι κ : Type*}

theorem reindex_mul_equiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M N : Matrix ι ι ℂ) :
    Matrix.reindex e e (M * N) = Matrix.reindex e e M * Matrix.reindex e e N := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem reindex_star_equiv (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    Matrix.reindex e e (star M) = star (Matrix.reindex e e M) := rfl

theorem trace_reindex_equiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

end reindex

/-! ## `k = 2`: tensor power, permutation operators, twirl -/

/-- the Kronecker square: `reindex e e (tpow 2 A) = A ⊗ₖ A` -/
theorem reindex_tpow_two (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) (tpow 2 A) = A ⊗ₖ A := by
  ext p q
  simp [Matrix.reindex_apply, tpow_apply, idxTwoEquiv_symm_apply, Fin.prod_univ_two,
    Matrix.kroneckerMap_apply]

/-- the identity permutation operator is the identity -/
theorem reindex_permOp_one :
    Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) (permOp d (1 : Equiv.Perm (Fin 2))) = 1 := by
  rw [permOp_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- the permutation operator of the transposition of the two slots is the swap operator -/
theorem reindex_permOp_swap :
    Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) (permOp d (Equiv.swap (0 : Fin 2) 1))
      = swapOp := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, idxTwoEquiv_symm_apply, permOp_apply,
    swapOp, Matrix.of_apply]
  have h : (![c, e] = ![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) ↔ (a = e ∧ b = c) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h1.symm, h0.symm⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h1.symm, h0.symm⟩
  simp only [h]

/-- conjugation by `tpow 2 A` becomes conjugation by `A ⊗ₖ A` -/
theorem reindex_tpow_two_conj (A : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d 2) (Idx d 2) ℂ) :
    Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) (tpow 2 A * X * star (tpow 2 A))
      = (A ⊗ₖ A) * Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) X * star (A ⊗ₖ A) := by
  rw [reindex_mul_equiv, reindex_mul_equiv, reindex_star_equiv, reindex_tpow_two]

/-- the degree-two twirl `twirlK 2`, read on `Fin d × Fin d`, is the entrywise Haar integral
`∫ (U ⊗ₖ U) X (U ⊗ₖ U)† dU` of `Rqc.twirl2_operator` -/
theorem reindex_twirlK_two (X : Matrix (Idx d 2) (Idx d 2) ℂ) :
    Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) (twirlK 2 X)
      = Matrix.of fun p q => ∫ U : UG d,
          (((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))
            * Matrix.reindex (idxTwoEquiv d) (idxTwoEquiv d) X
            * star ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))) p q
          ∂haarU := by
  ext p q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, twirlK_apply, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have h := congrFun (congrFun (reindex_tpow_two_conj (U : Matrix (Fin d) (Fin d) ℂ) X) p) q
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply] using h

/-! ## The degree-two twirl from the Weingarten formula -/

/-- **`Rqc.twirl2_operator` from the Weingarten calculus.**  The statement of `Rqc.twirl2_operator`
(for `d ≥ 2`, every operator `X` on `ℂ^d ⊗ ℂ^d`), derived from the degree-`k` Weingarten formula
`twirlK_eq_sum_Wg` at `k = 2` and the explicit `Wg d 2` of `Wg_k2_apply`, transported to
`Fin d × Fin d` by `reindex_twirlK_two`, `reindex_permOp_one` and `reindex_permOp_swap`.  It is
independent of the commutant argument of `Rqc.twirl2_operator`; the two proofs agree. -/
theorem twirl2_operator_of_weingarten (hd : 2 ≤ d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (Matrix.of fun p q => ∫ U : UG d,
        (((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) * X *
          star ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))) p q ∂haarU)
      = ((X.trace - (swapOp * X).trace / d) / ((d : ℂ) ^ 2 - 1)) •
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
        + (((swapOp * X).trace - X.trace / d) / ((d : ℂ) ^ 2 - 1)) • swapOp := by
  set e := idxTwoEquiv d with he
  -- `X` read on `Idx d 2`
  set Y : Matrix (Idx d 2) (Idx d 2) ℂ := Matrix.reindex e.symm e.symm X with hYdef
  have hY : Matrix.reindex e e Y = X := by
    ext p q
    simp [hYdef, Matrix.reindex_apply]
  have hd0 : (d : ℂ) ≠ 0 := natCast_ne_zero_of_two_le hd
  have hd1 : (d : ℂ) ^ 2 - 1 ≠ 0 := natCast_sq_sub_one_ne_zero hd
  -- the two Hilbert-Schmidt pairings
  have hT1 : trace (star (permOp d (1 : Equiv.Perm (Fin 2))) * Y) = X.trace := by
    rw [permOp_one, star_one, Matrix.one_mul, ← trace_reindex_equiv e, hY]
  have hTS : trace (star (permOp d (Equiv.swap (0 : Fin 2) 1)) * Y) = (swapOp * X).trace := by
    rw [star_permOp, Equiv.swap_inv, ← trace_reindex_equiv e, reindex_mul_equiv, hY]
    exact congrArg (fun M => (M * X).trace) reindex_permOp_swap
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_fin_two σ
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := swap_zero_one_ne_one.symm
  have hne' : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 := swap_zero_one_ne_one
  have hL : (Matrix.of fun p q => ∫ U : UG d,
        (((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) * X *
          star ((U : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))) p q ∂haarU)
      = Matrix.reindex e e (twirlK 2 Y) := by
    rw [reindex_twirlK_two, hY]
  have hlin : ∀ M : Matrix (Idx d 2) (Idx d 2) ℂ,
      Matrix.reindex e e M = Matrix.reindexLinearEquiv ℂ ℂ e e M := fun M => rfl
  rw [hL, twirlK_eq_sum_Wg hd Y, hsum, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne,
    hT1, hTS, hlin, map_add, map_smul, map_smul, ← hlin, ← hlin, reindex_permOp_one,
    reindex_permOp_swap]
  simp only [Wg_k2_apply hd, hne, hne', ite_true, ite_false]
  congr 2 <;> field_simp <;> ring

end Rqc.Weingarten
