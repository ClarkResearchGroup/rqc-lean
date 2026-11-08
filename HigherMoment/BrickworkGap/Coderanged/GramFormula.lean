import BrickworkGap.Coderanged.Statement
import RqcLean.Haar.Weingarten.PermCycles

/-!
# The Gram matrix of permutation states

Proves `GramFormula` (L298 of arXiv 2411.13739): `⟨σ|τ⟩ = q^{-|σ⁻¹τ|}`, i.e.
`gram1 q t σ τ = q ^ c(σ⁻¹τ) / q ^ t` where `c` is the number of cycles including fixed points
(`gram1_apply_eq_pow`, for all `q`). The key step is the core's `Rqc.card_fun_comp_perm_eq`: for
`π : Perm α` the functions `f : α → β` with `f ∘ π = f` are the functions constant on cycles, so there
are `|β| ^ c(π)` of them.
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

namespace GramAux

section Gram

theorem comp_symm_eq_iff {t q : ℕ} (σ τ : Perm (Fin t)) (i : Fin t → Fin q) :
    i ∘ τ.symm = i ∘ σ.symm ↔ i ∘ (σ⁻¹ * τ) = i := by
  constructor
  · intro h
    funext x
    have := congrFun h (τ x)
    simpa using this.symm
  · intro h
    funext x
    have := congrFun h (τ.symm x)
    simpa using this.symm

theorem permState_apply (q t : ℕ) (σ : Perm (Fin t)) (x : Site q t) :
    permState q t σ x =
      if x.2 = x.1 ∘ σ.symm then (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) else 0 := rfl

theorem gram1_eq_card (q t : ℕ) (σ τ : Perm (Fin t)) :
    gram1 q t σ τ = (Fintype.card {f : Fin t → Fin q // f ∘ (σ⁻¹ * τ) = f} : ℂ) *
      (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) ^ 2 := by
  set c : ℂ := (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) with hc
  have h1 : ∀ i j : Fin t → Fin q, inner ℂ (permState q t σ (i, j)) (permState q t τ (i, j)) =
      if i ∘ τ.symm = i ∘ σ.symm then (if j = i ∘ σ.symm then c ^ 2 else 0) else 0 := by
    intro i j
    rw [RCLike.inner_apply, permState_apply, permState_apply]
    dsimp only
    by_cases hP : i ∘ τ.symm = i ∘ σ.symm
    · by_cases hj : j = i ∘ σ.symm
      · simp [hP, hj, hc, sq]
      · simp [hP, hj]
    · have hP' : ¬ i ∘ σ.symm = i ∘ τ.symm := fun h => hP h.symm
      by_cases hj : j = i ∘ σ.symm
      · simp [hP, hP', hj]
      · simp [hP, hj]
  have h2 : ∀ i : Fin t → Fin q,
      (∑ j : Fin t → Fin q, if i ∘ τ.symm = i ∘ σ.symm then
        (if j = i ∘ σ.symm then c ^ 2 else 0) else 0) =
      if i ∘ τ.symm = i ∘ σ.symm then c ^ 2 else 0 := by
    intro i
    by_cases hP : i ∘ τ.symm = i ∘ σ.symm <;> simp [hP]
  have hcard : Fintype.card {f : Fin t → Fin q // f ∘ (σ⁻¹ * τ) = f} =
      (Finset.univ.filter fun i : Fin t → Fin q => i ∘ τ.symm = i ∘ σ.symm).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (comp_symm_eq_iff σ τ i).symm
  rw [gram1, Matrix.gram_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [h1, h2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]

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

end Gram

end GramAux

/-- `⟨σ|τ⟩ = q^{c(σ⁻¹τ)} / q^t` for every `q`, including `q = 0`. -/
theorem gram1_apply_eq_pow (q t : ℕ) (σ τ : Perm (Fin t)) :
    gram1 q t σ τ = (q : ℂ) ^ (σ⁻¹ * τ).partition.parts.card / (q : ℂ) ^ t := by
  rw [GramAux.gram1_eq_card, Rqc.card_fun_comp_perm_eq, GramAux.sqrt_inv_pow_sq, div_eq_mul_inv]
  simp

/-- Normalization check (L298): `⟨σ|τ⟩ = q^{c(σ⁻¹τ) - t} = q^{-|σ⁻¹τ|}`. -/
theorem gramFormula : GramFormula := fun q t _ => gram1_apply_eq_pow q t

end BrickworkGap
