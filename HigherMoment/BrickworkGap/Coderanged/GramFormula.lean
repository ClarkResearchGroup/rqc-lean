import BrickworkGap.Coderanged.Statement
import RqcLean.Haar.Weingarten.Gram

/-!
# The Gram matrix of permutation states

Proves `GramFormula` (L298 of arXiv 2411.13739): `⟨σ|τ⟩ = q^{-|σ⁻¹τ|}`, i.e.
`gram1 q t σ τ = q ^ c(σ⁻¹τ) / q ^ t` where `c` is the number of cycles including fixed points
(`gram1_apply_eq_pow`, for all `q`). Everything is read off from the core's Gram matrix of the
permutation operators (`Rqc.Weingarten.gram`, `RqcLean/Haar/Weingarten/Gram.lean`):

* `permState_apply_eq_permOp`: `|σ⟩ (i, j) = q^{-t/2} · permOp q σ j i`, i.e. `|σ⟩` is the
  vectorised transpose of the permutation operator `permOp q σ`, normalized;
* `gram1_eq_smul_gram`: `gram1 q t = q⁻ᵗ • Rqc.Weingarten.gram q t` (no reindexing of `S_t`);
* `gram1_apply_eq_pow`, `gramFormula` (from `Rqc.Weingarten.gram_eq_pow_numCycles`).
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

theorem permState_apply (q t : ℕ) (σ : Perm (Fin t)) (x : Site q t) :
    permState q t σ x =
      if x.2 = x.1 ∘ σ.symm then (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) else 0 := rfl

namespace GramAux

theorem sqrt_inv_pow_sq (q t : ℕ) :
    (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) ^ 2 = (((q : ℂ) ^ t)⁻¹) := by
  have h : ((Real.sqrt q)⁻¹ ^ t) ^ 2 = ((q : ℝ) ^ t)⁻¹ := by
    calc ((Real.sqrt q)⁻¹ ^ t) ^ 2 = (((Real.sqrt q)⁻¹) ^ 2) ^ t := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ = ((q : ℝ) ^ t)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_pow]
  rw [← Complex.ofReal_pow, h]
  push_cast
  rfl

end GramAux

/-- `|σ⟩ (i, j) = q^{-t/2} · permOp q σ j i`: `j = i ∘ σ⁻¹` iff `i = j ∘ σ` -/
theorem permState_apply_eq_permOp (q t : ℕ) (σ : Perm (Fin t)) (x : Site q t) :
    permState q t σ x = (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) * Rqc.Weingarten.permOp q σ x.2 x.1 := by
  rw [permState_apply, Rqc.Weingarten.permOp_apply]
  have h : x.2 = x.1 ∘ σ.symm ↔ x.1 = x.2 ∘ σ := by
    rw [Equiv.eq_comp_symm, eq_comm]
  by_cases hx : x.1 = x.2 ∘ σ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (h.2 hx)), ite_eq_left_of_eq_true _ _ (eq_true hx),
      mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt h.1 hx)),
      ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero]

/-- the Gram matrix of the permutation states is `q⁻ᵗ` times the core Gram matrix of the
permutation operators -/
theorem gram1_eq_smul_gram (q t : ℕ) :
    gram1 q t = ((q : ℂ) ^ t)⁻¹ • Rqc.Weingarten.gram q t := by
  ext σ τ
  rw [gram1, Matrix.gram_apply, PiLp.inner_apply, Fintype.sum_prod_type, Matrix.smul_apply,
    Rqc.Weingarten.gram_apply, smul_eq_mul, ← GramAux.sqrt_inv_pow_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, RCLike.inner_apply, permState_apply_eq_permOp, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def]
  ring

/-- `⟨σ|τ⟩ = q^{c(σ⁻¹τ)} / q^t` for every `q`, including `q = 0`. -/
theorem gram1_apply_eq_pow (q t : ℕ) (σ τ : Perm (Fin t)) :
    gram1 q t σ τ = (q : ℂ) ^ (σ⁻¹ * τ).partition.parts.card / (q : ℂ) ^ t := by
  rw [gram1_eq_smul_gram, Matrix.smul_apply, Rqc.Weingarten.gram_eq_pow_numCycles,
    Rqc.Weingarten.numCycles_eq_card_parts_partition, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Normalization check (L298): `⟨σ|τ⟩ = q^{c(σ⁻¹τ) - t} = q^{-|σ⁻¹τ|}`. -/
theorem gramFormula : GramFormula := fun q t _ => gram1_apply_eq_pow q t

end BrickworkGap
