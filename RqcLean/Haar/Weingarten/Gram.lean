import RqcLean.Haar.Weingarten.Basic
import RqcLean.Haar.Weingarten.PermCycles
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin

/-!
# General Weingarten calculus: the Gram matrix of the permutation operators

For `k ≤ d` (and only then) the `k!` permutation operators `permOp d σ` on `(ℂ^d)^{⊗k}` are
linearly independent, so their Gram matrix `gram d k σ τ = trace ((permOp d σ)ᴴ * permOp d τ)` for the Hilbert-Schmidt
inner product is positive definite, in particular invertible, and the Weingarten matrix
`Wg d k = (gram d k)⁻¹` is a two-sided inverse.  The entries of the Gram matrix are
`d ^ #cycles(σ⁻¹ * τ)`.

## Main results

* `permOp_apply_comp_of_injective`, `permOpCols`, `permOpCols_mulVec_apply_of_injective`: reading off the
  coefficient of `permOp d π` in a combination `∑ σ, x σ • permOp d σ` at the entry `(i₀, i₀ ∘ π)` of an
  injective `i₀`; `linearIndependent_permOp`: for `k ≤ d` the family `σ ↦ permOp d σ` is linearly
  independent over `ℂ`;
* `gram_eq_conjTranspose_mul_self`: `gram d k = Bᴴ * B` for the matrix `B = permOpCols d k` whose columns
  are the vectorised permutation operators;
* `posDef_gram`: `(gram d k).PosDef` for `k ≤ d`; hence `isUnit_gram`, `isUnit_det_gram`, `det_gram_ne_zero`,
  `Wg_mul_gram_of_le`, `gram_mul_Wg_of_le` (`Wg d k * gram d k = 1 = gram d k * Wg d k`), `posDef_Wg`;
* the converse, for `d < k`: `sum_sign_smul_permOp_eq_zero` (`∑ σ, sign σ • permOp d σ = 0`),
  `not_linearIndependent_permOp`, `gram_mulVec_sign_eq_zero`, `not_isUnit_gram`; hence
  `linearIndependent_permOp_iff` and `isUnit_gram_iff : IsUnit (gram d k) ↔ k ≤ d`;
* `numCycles σ`: the number of cycles of `σ` (fixed points included), the cardinality of the quotient of
  `Fin k` by `Equiv.Perm.SameCycle`; `numCycles_eq_card_parts_partition`: it is Mathlib's
  `σ.partition.parts.card` (the generic cycle counts are in `Weingarten/PermCycles`); `numCycles_one`,
  `numCycles_swap_zero_one`;
  `numCycles_eq_card_cycleType_add_card_fixed`: `numCycles σ = σ.cycleType.card + #fixed points`, and
  `numCycles_eq_card_cycleType_add_sub_card_support` (the same with `k - #support σ`);
  `card_filter_eq_comp`: `#{i | i = i ∘ σ} = d ^ numCycles σ`; `trace_permOp_eq_pow_numCycles`:
  `trace (permOp d σ) = d ^ numCycles σ`; `gram_eq_pow_numCycles`:
  `gram d k σ τ = d ^ numCycles (σ⁻¹ * τ)`; `gram_self`: `gram d k σ σ = d ^ k`;
* the small cases: `k = 1` (`gram_k1 : gram d 1 = d • 1`, `Wg_k1 : Wg d 1 = d⁻¹ • 1`, `Wg_k1_apply`) and
  `k = 2` (`perm_fin_two`, `swap_zero_one_ne_one`; `gram_k2_apply`: `gram d 2` has entries `d²` and `d`;
  `Wg_k2_apply`: `Wg d 2` has diagonal `1/(d²-1)` and off-diagonal `-1/(d (d²-1))`, the familiar
  degree-two Weingarten function).

Symmetry and left invariance of `gram` and `Wg` (valid for all `d`, `k`) are in `Weingarten/Basic`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace Rqc.Weingarten

variable {d k : ℕ}

/-! ## Linear independence of the permutation operators -/

/-- evaluating `permOp d σ` at `(i₀, i₀ ∘ π)` for an injective `i₀` picks out `σ = π` -/
theorem permOp_apply_comp_of_injective {i₀ : Idx d k} (hi : Function.Injective i₀)
    (σ π : Equiv.Perm (Fin k)) :
    permOp d σ i₀ (i₀ ∘ π) = if π = σ then 1 else 0 := by
  rw [permOp_apply]
  have h1 : (i₀ ∘ ⇑π = i₀ ∘ ⇑σ) ↔ π = σ := by
    rw [hi.comp_left.eq_iff]
    exact DFunLike.coe_fn_eq
  simp only [h1]

/-- the vectorised permutation operators as the columns of a matrix indexed by
`(Idx d k × Idx d k) × Perm (Fin k)` -/
def permOpCols (d k : ℕ) : Matrix (Idx d k × Idx d k) (Equiv.Perm (Fin k)) ℂ :=
  Matrix.of fun p σ => permOp d σ p.1 p.2

theorem permOpCols_apply (p : Idx d k × Idx d k) (σ : Equiv.Perm (Fin k)) :
    permOpCols d k p σ = permOp d σ p.1 p.2 := rfl

/-- reading off the coefficient of `permOp d π` in a combination `∑ σ, x σ • permOp d σ` at the entry
`(i₀, i₀ ∘ π)` for an injective `i₀` -/
theorem permOpCols_mulVec_apply_of_injective {i₀ : Idx d k} (hi : Function.Injective i₀)
    (x : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    (permOpCols d k *ᵥ x) (i₀, i₀ ∘ π) = x π := by
  simp [Matrix.mulVec, dotProduct, permOpCols_apply, permOp_apply_comp_of_injective hi]

/-- for `k ≤ d` the vectorisation map `x ↦ ∑ σ, x σ • permOp d σ` is injective -/
theorem permOpCols_mulVec_injective (h : k ≤ d) : Function.Injective (permOpCols d k).mulVec := by
  intro x y hxy
  funext π
  rw [← permOpCols_mulVec_apply_of_injective (Fin.castLE_injective h) x π,
    ← permOpCols_mulVec_apply_of_injective (Fin.castLE_injective h) y π, hxy]

/-- for `k ≤ d` the permutation operators of `S_k` on `(ℂ^d)^{⊗k}` are linearly independent -/
theorem linearIndependent_permOp (h : k ≤ d) :
    LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) => permOp d σ) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx π
  have hi := Fin.castLE_injective h
  have := congrFun (congrFun hx (Fin.castLE h)) (Fin.castLE h ∘ π)
  simpa [Matrix.sum_apply, permOp_apply_comp_of_injective hi] using this

/-! ## The Gram matrix is positive definite -/

theorem gram_eq_conjTranspose_mul_self (d k : ℕ) :
    gram d k = (permOpCols d k)ᴴ * permOpCols d k := by
  ext σ τ
  simp only [gram_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply, permOpCols_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- the Gram matrix of the permutation operators is positive definite for `k ≤ d` -/
theorem posDef_gram (h : k ≤ d) : (gram d k).PosDef := by
  rw [gram_eq_conjTranspose_mul_self]
  exact Matrix.PosDef.conjTranspose_mul_self _ (permOpCols_mulVec_injective h)

theorem isUnit_gram (h : k ≤ d) : IsUnit (gram d k) := (posDef_gram h).isUnit

/-- the Gram matrix is invertible for `k ≤ d` (the hypothesis of `Wg_mul_gram` and `gram_mul_Wg`) -/
theorem isUnit_det_gram (h : k ≤ d) : IsUnit (gram d k).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram h)

theorem det_gram_ne_zero (h : k ≤ d) : (gram d k).det ≠ 0 := (isUnit_det_gram h).ne_zero

/-- `Wg d k * gram d k = 1` for `k ≤ d` -/
theorem Wg_mul_gram_of_le (h : k ≤ d) : Wg d k * gram d k = 1 := Wg_mul_gram (isUnit_det_gram h)

/-- `gram d k * Wg d k = 1` for `k ≤ d` -/
theorem gram_mul_Wg_of_le (h : k ≤ d) : gram d k * Wg d k = 1 := gram_mul_Wg (isUnit_det_gram h)

/-- the Weingarten matrix is positive definite for `k ≤ d` -/
theorem posDef_Wg (h : k ≤ d) : (Wg d k).PosDef := (posDef_gram h).inv

/-! ## The converse: for `d < k` the permutation operators are dependent -/

/-- for `d < k` the antisymmetrizer vanishes: `∑ σ, sign σ • permOp d σ = 0` (every `i : Fin k → Fin d`
repeats a value, `i a = i b`, and `σ ↦ swap a b * σ` is a sign-reversing bijection fixing the entries
in row `i`) -/
theorem sum_sign_smul_permOp_eq_zero (h : d < k) :
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp d σ = 0 := by
  classical
  ext i j
  obtain ⟨a, b, hne, hab⟩ : ∃ a b : Fin k, a ≠ b ∧ i a = i b :=
    Fintype.exists_ne_map_eq_of_card_lt i (by simpa using h)
  have hi : i ∘ ⇑(Equiv.swap a b) = i := by
    funext m
    simp only [Function.comp_apply]
    rcases eq_or_ne m a with rfl | ha
    · simp [hab]
    rcases eq_or_ne m b with rfl | hb
    · simp [hab]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [Matrix.sum_apply, Matrix.zero_apply]
  set S := ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp d σ) i j
  have hneg : S = -S := by
    calc S = ∑ σ : Equiv.Perm (Fin k), (((Equiv.Perm.sign (Equiv.swap a b * σ) : ℤ) : ℂ) •
            permOp d (Equiv.swap a b * σ)) i j :=
          (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))
            (fun σ => (((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp d σ) i j)).symm
      _ = ∑ σ : Equiv.Perm (Fin k), -((((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp d σ) i j) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hc : i ∘ ⇑(Equiv.swap a b * σ) = i ∘ ⇑σ := by
            rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hi]
          rw [Matrix.smul_apply, Matrix.smul_apply, permOp_apply, permOp_apply, hc,
            Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
          push_cast
          ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  linear_combination hneg / 2

/-- for `d < k` the permutation operators of `S_k` on `(ℂ^d)^{⊗k}` are linearly dependent -/
theorem not_linearIndependent_permOp (h : d < k) :
    ¬ LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) => permOp d σ) := by
  intro hli
  have := Fintype.linearIndependent_iff.1 hli (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ))
    (sum_sign_smul_permOp_eq_zero h) 1
  simp at this

theorem linearIndependent_permOp_iff :
    LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) => permOp d σ) ↔ k ≤ d :=
  ⟨fun hli => not_lt.1 fun h => not_linearIndependent_permOp h hli, linearIndependent_permOp⟩

/-- for `d < k` the sign vector is in the kernel of the Gram matrix -/
theorem gram_mulVec_sign_eq_zero (h : d < k) :
    gram d k *ᵥ (fun σ : Equiv.Perm (Fin k) => ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
  have hB : permOpCols d k *ᵥ (fun σ : Equiv.Perm (Fin k) => ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
    funext p
    have := congrFun (congrFun (sum_sign_smul_permOp_eq_zero (d := d) h) p.1) p.2
    simpa [Matrix.mulVec, dotProduct, permOpCols_apply, Matrix.sum_apply, mul_comm] using this
  rw [gram_eq_conjTranspose_mul_self, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero]

/-- for `d < k` the Gram matrix of the permutation operators is singular -/
theorem not_isUnit_gram (h : d < k) : ¬ IsUnit (gram d k) := by
  intro hu
  have h0 := (Matrix.mulVec_injective_iff_isUnit.2 hu)
    ((gram_mulVec_sign_eq_zero h).trans (Matrix.mulVec_zero _).symm)
  have := congrFun h0 1
  simp at this

/-- the Gram matrix of the permutation operators is invertible exactly when `k ≤ d` -/
theorem isUnit_gram_iff : IsUnit (gram d k) ↔ k ≤ d :=
  ⟨fun hu => not_lt.1 fun h => not_isUnit_gram h hu, isUnit_gram⟩

/-! ## Cycles: `trace (permOp σ) = d ^ #cycles σ` -/

/-- the number of cycles of `σ`, fixed points included: the cardinality of `Fin k` modulo
`Equiv.Perm.SameCycle σ` -/
def numCycles {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

theorem numCycles_eq_fintype_card {k : ℕ} (σ : Equiv.Perm (Fin k))
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    numCycles σ = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  Nat.card_eq_fintype_card

/-- `numCycles σ` is Mathlib's count of the cycles of `σ`: the number of parts of `σ.partition` -/
theorem numCycles_eq_card_parts_partition {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    numCycles σ = σ.partition.parts.card :=
  card_quotient_sameCycle σ

/-- a function `i` with `i = i ∘ σ` is constant on the cycles of `σ` -/
theorem eq_of_sameCycle_of_eq_comp {k : ℕ} {σ : Equiv.Perm (Fin k)} {i : Idx d k}
    (hi : i = i ∘ σ) {a b : Fin k} (hab : σ.SameCycle a b) : i a = i b :=
  apply_eq_of_sameCycle_of_comp_eq hi.symm hab

/-- the functions `i : Fin k → Fin d` with `i = i ∘ σ` are the functions of the cycles of `σ`:
there are `d ^ #cycles σ` of them -/
theorem card_filter_eq_comp (σ : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun i : Idx d k => i = i ∘ σ).card = d ^ numCycles σ := by
  classical
  have h := card_fun_comp_perm_eq (β := Fin d) σ
  rw [Fintype.card_fin, Fintype.card_subtype] at h
  rw [numCycles_eq_card_parts_partition, ← h]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => eq_comm)

/-- `trace (permOp d σ) = d ^ #cycles σ` -/
theorem trace_permOp_eq_pow_numCycles (σ : Equiv.Perm (Fin k)) :
    (permOp d σ).trace = (d : ℂ) ^ numCycles σ := by
  rw [trace_permOp, card_filter_eq_comp]
  push_cast
  rfl

/-- the entries of the Gram matrix are `d ^ #cycles(σ⁻¹ τ)` -/
theorem gram_eq_pow_numCycles (σ τ : Equiv.Perm (Fin k)) :
    gram d k σ τ = (d : ℂ) ^ numCycles (σ⁻¹ * τ) := by
  rw [gram_eq_trace_permOp, trace_permOp_eq_pow_numCycles]

theorem numCycles_one (k : ℕ) : numCycles (1 : Equiv.Perm (Fin k)) = k := by
  classical
  unfold numCycles
  have e : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin k))) ≃ Fin k :=
    Equiv.ofBijective (Quotient.lift id (fun a b hab => Equiv.Perm.sameCycle_one.mp hab))
      ⟨fun x y hxy => by
        induction x using Quotient.inductionOn
        induction y using Quotient.inductionOn
        exact Quotient.sound (Equiv.Perm.sameCycle_one.mpr hxy),
       fun a => ⟨Quotient.mk _ a, rfl⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `numCycles` through Mathlib's cycle API: the number of nontrivial cycles
(`Equiv.Perm.cycleType.card`) plus the number of fixed points -/
theorem numCycles_eq_card_cycleType_add_card_fixed {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    numCycles σ = σ.cycleType.card + (Finset.univ.filter fun a => σ a = a).card := by
  rw [numCycles_eq_card_parts_partition, card_parts_partition_eq_card_cycleType_add_card_fixed]

/-- `numCycles σ = #(nontrivial cycles) + (k - #support σ)` -/
theorem numCycles_eq_card_cycleType_add_sub_card_support {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    numCycles σ = σ.cycleType.card + (k - σ.support.card) := by
  classical
  rw [numCycles_eq_card_cycleType_add_card_fixed]
  congr 1
  have h : (Finset.univ.filter fun a => σ a = a) = σ.supportᶜ := by
    ext a
    simp [Equiv.Perm.mem_support]
  rw [h, Finset.card_compl, Fintype.card_fin]

/-- the diagonal entries of the Gram matrix are `d ^ k` -/
theorem gram_self (σ : Equiv.Perm (Fin k)) : gram d k σ σ = (d : ℂ) ^ k := by
  rw [gram_eq_pow_numCycles, inv_mul_cancel, numCycles_one]

/-! ## The cases `k = 1` and `k = 2` -/

/-- `k = 1`: `gram d 1 = d • 1` -/
theorem gram_k1 (d : ℕ) :
    gram d 1 = (d : ℂ) • (1 : Matrix (Equiv.Perm (Fin 1)) (Equiv.Perm (Fin 1)) ℂ) := by
  ext σ τ
  obtain rfl : σ = τ := Subsingleton.elim σ τ
  simp [gram_self]

/-- `k = 1`: `Wg d 1 = d⁻¹ • 1` (also for `d = 0`, where both sides vanish) -/
theorem Wg_k1 (d : ℕ) :
    Wg d 1 = (d : ℂ)⁻¹ • (1 : Matrix (Equiv.Perm (Fin 1)) (Equiv.Perm (Fin 1)) ℂ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Wg, gram_k1]
  · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    refine Matrix.inv_eq_right_inv ?_
    rw [gram_k1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hd', one_smul,
      Matrix.one_mul]

/-- `k = 1`: every entry of `Wg d 1` is `1 / d` -/
theorem Wg_k1_apply (d : ℕ) (σ τ : Equiv.Perm (Fin 1)) : Wg d 1 σ τ = (d : ℂ)⁻¹ := by
  obtain rfl : σ = τ := Subsingleton.elim σ τ
  simp [Wg_k1]

theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

theorem swap_zero_one_ne_one : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide

/-- the transposition of `Fin 2` has a single cycle -/
theorem numCycles_swap_zero_one : numCycles (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by
  classical
  unfold numCycles
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  have h01 : (Equiv.swap (0 : Fin 2) 1).SameCycle 0 1 :=
    ⟨1, by simp⟩
  have hall : ∀ a b : Fin 2, (Equiv.swap (0 : Fin 2) 1).SameCycle a b := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact h01
    · exact h01.symm
    · exact Equiv.Perm.SameCycle.refl _ _
  refine ⟨Quotient.mk _ 0, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | _ a => exact (Quotient.sound (hall 0 a)).symm

/-- `k = 2`: `gram d 2 σ τ` is `d ^ 2` on the diagonal and `d` off it -/
theorem gram_k2_apply (σ τ : Equiv.Perm (Fin 2)) :
    gram d 2 σ τ = if σ = τ then (d : ℂ) ^ 2 else (d : ℂ) := by
  by_cases h : σ = τ
  · subst h
    simp [gram_self]
  · have h1 : σ⁻¹ * τ = Equiv.swap 0 1 :=
      (perm_fin_two _).resolve_left (fun h' => h (inv_mul_eq_one.mp h'))
    rw [gram_eq_pow_numCycles, h1, numCycles_swap_zero_one, pow_one]
    simp [h]

/-- `k = 2`: the Weingarten matrix, `1 / (d² - 1)` on the diagonal and `-1 / (d (d² - 1))` off it
(`d ≥ 2`) -/
theorem Wg_k2_apply (hd : 2 ≤ d) (σ τ : Equiv.Perm (Fin 2)) :
    Wg d 2 σ τ = if σ = τ then 1 / ((d : ℂ) ^ 2 - 1) else -1 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1)) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have ha : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    intro h
    have h' : (d : ℂ) ^ 2 = 1 := by linear_combination h
    have : d ^ 2 = 1 := by exact_mod_cast h'
    nlinarith
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact perm_fin_two σ
  set W : Matrix (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2)) ℂ :=
    Matrix.of fun σ τ => if σ = τ then 1 / ((d : ℂ) ^ 2 - 1) else -1 / ((d : ℂ) * ((d : ℂ) ^ 2 - 1))
    with hW
  have hmul : gram d 2 * W = 1 := by
    ext σ τ
    rw [Matrix.mul_apply, hsum, Finset.sum_pair swap_zero_one_ne_one.symm]
    rcases perm_fin_two σ with rfl | rfl <;> rcases perm_fin_two τ with rfl | rfl <;>
      simp [gram_k2_apply, hW, swap_zero_one_ne_one.symm] <;> field_simp <;> ring
  have hWg : Wg d 2 = W := Matrix.inv_eq_right_inv hmul
  rw [hWg]
  rfl

end Rqc.Weingarten
