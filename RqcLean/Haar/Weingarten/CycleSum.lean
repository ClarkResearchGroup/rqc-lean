import RqcLean.Haar.Weingarten.Gram
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Cycle-count sums over the symmetric group and the gluing constant `γ(D, k)`

The generating function of the cycle counts of the permutations of `k` letters is the rising factorial:

  `Σ_{σ ∈ S_k} x ^ #cycles(σ) = x (x + 1) ⋯ (x + k - 1)`.

For the Gram matrix of the permutation operators on `(ℂ^D)^{⊗k}` this says that every row sums to
`D (D + 1) ⋯ (D + k - 1) = D^k (1 + γ(D, k))`, where

  `γ(D, k) = Π_{j < k} (1 + j / D) - 1 ≤ exp (k (k - 1) / (2 D)) - 1`

(`glueGamma`).  This is the Gershgorin constant of the Gram matrix: the off-diagonal entries of a row of
`gram D k / D^k` sum to `γ(D, k)` (`sum_ne_one_gram_eq`).  It is the error constant of the gluing lemma of
Schuster–Haferkamp–Huang (arXiv 2407.07754, Lemma 8; module `Weingarten/Gluing`).

## Main results

* `sum_pow_card_parts_partition`: `Σ_{σ : Perm (Fin k)} x ^ σ.partition.parts.card = Π_{j < k} (x + j)` in any
  commutative semiring; `sum_pow_numCycles` (the same with `numCycles`);
* `glueGamma`, `glueGamma_nonneg`, `glueGamma_le_exp`, `glueGamma_anti` (antitone in `D`);
* `sum_gram_one_eq` and `sum_ne_one_gram_eq`: `Σ_σ gram D k σ 1 = D^k (1 + γ)` and `Σ_{σ ≠ 1} gram D k σ 1 = D^k γ`
  (real forms `sum_ne_one_pow_numCycles_eq`);
* right invariance: `gram_mul_right`, `Wg_mul_right` (`gram D k (σ ρ) (τ ρ) = gram D k σ τ`, the same for `Wg`),
  and `Wg_apply_eq_Wg_one_right` (`Wg D k σ τ = Wg D k (σ τ⁻¹) 1`).
-/

open Equiv Equiv.Perm Finset

namespace Rqc.Weingarten

/-! ## The rising factorial -/

/-- `Σ_{σ ∈ S_k} x ^ #cycles σ = x (x + 1) ⋯ (x + k - 1)`. -/
theorem sum_pow_card_parts_partition {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    ∑ σ : Perm (Fin k), x ^ σ.partition.parts.card = ∏ j ∈ range k, (x + j) := by
  induction k with
  | zero =>
    simp only [Finset.univ_unique, Finset.sum_singleton, range_zero, prod_empty]
    rw [card_parts_partition_eq_card_cycleType_add_card_fixed]
    simp
  | succ k ih =>
    let e : Fin (k + 1) ≃ Option (Fin k) := finSuccEquiv k
    have h1 : ∑ σ : Perm (Fin (k + 1)), x ^ σ.partition.parts.card
        = ∑ σ : Perm (Option (Fin k)), x ^ σ.partition.parts.card := by
      rw [← Equiv.sum_comp (e.permCongr)]
      exact Finset.sum_congr rfl fun σ _ => by rw [card_parts_partition_permCongr]
    have h2 : ∑ σ : Perm (Option (Fin k)), x ^ σ.partition.parts.card
        = ∑ p : Option (Fin k) × Perm (Fin k),
            x ^ (p.2.partition.parts.card + if p.1 = none then 1 else 0) := by
      rw [← Equiv.sum_comp (Equiv.Perm.decomposeOption (α := Fin k))
        (fun p => x ^ (p.2.partition.parts.card + if p.1 = none then 1 else 0))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [card_parts_partition_removeNone]
      rfl
    rw [h1, h2, Fintype.sum_prod_type, Fintype.sum_option, prod_range_succ, ← ih]
    simp only [ite_true, reduceCtorEq, ite_false, add_zero, pow_add, pow_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring

/-- `Σ_{σ ∈ S_k} x ^ numCycles σ = x (x + 1) ⋯ (x + k - 1)`. -/
theorem sum_pow_numCycles {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    ∑ σ : Perm (Fin k), x ^ numCycles σ = ∏ j ∈ range k, (x + j) := by
  simp only [numCycles_eq_card_parts_partition]
  exact sum_pow_card_parts_partition x k

/-! ## The gluing constant -/

/-- The Gershgorin constant of the Gram matrix of `S_k` on `(ℂ^D)^{⊗k}`:
`γ(D, k) = Π_{j < k} (1 + j / D) - 1 = D (D + 1) ⋯ (D + k - 1) / D^k - 1`. -/
noncomputable def glueGamma (D k : ℕ) : ℝ := (∏ j ∈ range k, (1 + (j : ℝ) / D)) - 1

theorem one_le_prod_glue (D k : ℕ) : 1 ≤ ∏ j ∈ range k, (1 + (j : ℝ) / D) :=
  Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (by positivity)

theorem glueGamma_nonneg (D k : ℕ) : 0 ≤ glueGamma D k := by
  unfold glueGamma
  linarith [one_le_prod_glue D k]

/-- `1 + γ(D, k) ≤ exp (k (k - 1) / (2 D))`. -/
theorem one_add_glueGamma_le_exp (D k : ℕ) :
    1 + glueGamma D k ≤ Real.exp ((k : ℝ) * (k - 1) / (2 * D)) := by
  unfold glueGamma
  rw [add_sub_cancel]
  have hsum : ∑ j ∈ range k, (j : ℝ) / D = (k : ℝ) * (k - 1) / (2 * D) := by
    rw [← Finset.sum_div]
    have h := Finset.sum_range_id_mul_two k
    have h' : (∑ j ∈ range k, (j : ℝ)) * 2 = (k : ℝ) * (k - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at this
      rw [this]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · rw [Nat.cast_sub hk]; simp
    rw [← h']
    ring
  rw [← hsum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  have := Real.add_one_le_exp ((j : ℝ) / D)
  linarith

/-- `γ(D, k) ≤ exp (k (k - 1) / (2 D)) - 1`. -/
theorem glueGamma_le_exp (D k : ℕ) :
    glueGamma D k ≤ Real.exp ((k : ℝ) * (k - 1) / (2 * D)) - 1 := by
  linarith [one_add_glueGamma_le_exp D k]

/-- `γ(D, k)` is antitone in `D > 0`. -/
theorem glueGamma_anti {D D' k : ℕ} (hD : 0 < D) (h : D ≤ D') : glueGamma D' k ≤ glueGamma D k := by
  unfold glueGamma
  have hD' : (0 : ℝ) < D' := by exact_mod_cast hD.trans_le h
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hle : (D : ℝ) ≤ D' := by exact_mod_cast h
  refine sub_le_sub_right (Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_) 1
  have := div_le_div_of_nonneg_left (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hDr hle
  linarith

/-! ## Row sums of the Gram matrix -/

/-- the real cycle sum: `Σ_σ D ^ numCycles σ = D^k (1 + γ(D, k))` for `D > 0` -/
theorem sum_pow_numCycles_eq {D : ℕ} (hD : 0 < D) (k : ℕ) :
    ∑ σ : Perm (Fin k), (D : ℝ) ^ numCycles σ = (D : ℝ) ^ k * (1 + glueGamma D k) := by
  rw [sum_pow_numCycles, glueGamma, add_sub_cancel, ← Finset.card_range k, ← Finset.prod_const,
    Finset.card_range, ← Finset.prod_mul_distrib]
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  refine Finset.prod_congr rfl fun j _ => ?_
  field_simp

/-- `Σ_{σ ≠ 1} D ^ numCycles σ = D^k γ(D, k)` for `D > 0` -/
theorem sum_ne_one_pow_numCycles_eq {D : ℕ} (hD : 0 < D) (k : ℕ) :
    ∑ σ ∈ Finset.univ.erase (1 : Perm (Fin k)), (D : ℝ) ^ numCycles σ = (D : ℝ) ^ k * glueGamma D k := by
  have h := sum_pow_numCycles_eq hD k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), numCycles_one] at h
  linarith

/-- the entries `gram D k σ 1` are the real numbers `D ^ numCycles σ⁻¹` -/
theorem gram_apply_one (D : ℕ) {k : ℕ} (σ : Perm (Fin k)) :
    gram D k σ 1 = (((D : ℝ) ^ numCycles σ⁻¹ : ℝ) : ℂ) := by
  rw [gram_eq_pow_numCycles, mul_one]
  push_cast
  rfl

/-- `numCycles σ⁻¹ = numCycles σ` -/
theorem numCycles_inv {k : ℕ} (σ : Perm (Fin k)) : numCycles σ⁻¹ = numCycles σ := by
  apply Nat.pow_right_injective (le_refl 2)
  have h1 := trace_permOp_inv (d := 2) σ
  rw [trace_permOp_eq_pow_numCycles, trace_permOp_eq_pow_numCycles] at h1
  exact_mod_cast h1

/-- the real off-diagonal row sum of the Gram matrix: `Σ_{σ ≠ 1} D ^ numCycles σ⁻¹ = D^k γ(D, k)` -/
theorem sum_ne_one_gram_eq {D : ℕ} (hD : 0 < D) (k : ℕ) :
    ∑ σ ∈ Finset.univ.erase (1 : Perm (Fin k)), (D : ℝ) ^ numCycles σ⁻¹ = (D : ℝ) ^ k * glueGamma D k := by
  simp only [numCycles_inv]
  exact sum_ne_one_pow_numCycles_eq hD k

/-! ## Right invariance -/

/-- the Gram matrix is invariant under multiplying both arguments from the right by `ρ` -/
theorem gram_mul_right {d k : ℕ} (ρ σ τ : Perm (Fin k)) :
    gram d k (σ * ρ) (τ * ρ) = gram d k σ τ := by
  rw [gram_eq_trace_permOp, gram_eq_trace_permOp, _root_.mul_inv_rev, mul_assoc, ← mul_assoc σ⁻¹,
    ← permOp_mul (d := d), ← permOp_mul (d := d), Matrix.trace_mul_comm, mul_assoc,
    permOp_mul, mul_inv_cancel, permOp_one, mul_one]

/-- the Weingarten matrix is invariant under multiplying both arguments from the right by `ρ` -/
theorem Wg_mul_right {d k : ℕ} (ρ σ τ : Perm (Fin k)) :
    Wg d k (σ * ρ) (τ * ρ) = Wg d k σ τ := by
  have h : (gram d k).submatrix (Equiv.mulRight ρ) (Equiv.mulRight ρ) = gram d k := by
    ext σ τ
    rw [Matrix.submatrix_apply]
    exact gram_mul_right (d := d) ρ σ τ
  have h2 : (Wg d k).submatrix (Equiv.mulRight ρ) (Equiv.mulRight ρ) = Wg d k := by
    rw [Wg, ← Matrix.inv_submatrix_equiv, h]
  exact congrFun (congrFun h2 σ) τ

/-- the Weingarten matrix is a function of `σ τ⁻¹` -/
theorem Wg_apply_eq_Wg_one_right {d k : ℕ} (σ τ : Perm (Fin k)) :
    Wg d k σ τ = Wg d k (σ * τ⁻¹) 1 := by
  rw [← Wg_mul_right τ⁻¹ σ τ, mul_inv_cancel]

/-- the Gram matrix is a function of `σ τ⁻¹` -/
theorem gram_apply_eq_gram_one_right {d k : ℕ} (σ τ : Perm (Fin k)) :
    gram d k σ τ = gram d k (σ * τ⁻¹) 1 := by
  rw [← gram_mul_right τ⁻¹ σ τ, mul_inv_cancel]

end Rqc.Weingarten
