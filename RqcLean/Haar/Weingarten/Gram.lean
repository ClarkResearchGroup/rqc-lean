import RqcLean.Haar.Weingarten.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin

/-!
# General Weingarten calculus: the Gram matrix of the permutation operators

For `k ≤ d` the `k!` permutation operators `permOp d σ` on `(ℂ^d)^{⊗k}` are linearly independent, so
their Gram matrix `gram d k σ τ = trace ((permOp d σ)ᴴ * permOp d τ)` for the Hilbert-Schmidt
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
* `numCycles σ`: the number of cycles of `σ` (fixed points included), the cardinality of the quotient of
  `Fin k` by `Equiv.Perm.SameCycle`; `numCycles_one`, `numCycles_swap_zero_one`;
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

/-! ## Cycles: `trace (permOp σ) = d ^ #cycles σ` -/

/-- the number of cycles of `σ`, fixed points included: the cardinality of `Fin k` modulo
`Equiv.Perm.SameCycle σ` -/
def numCycles {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

theorem numCycles_eq_fintype_card {k : ℕ} (σ : Equiv.Perm (Fin k))
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    numCycles σ = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  Nat.card_eq_fintype_card

/-- a function `i` with `i = i ∘ σ` is constant on the cycles of `σ` -/
theorem eq_of_sameCycle_of_eq_comp {k : ℕ} {σ : Equiv.Perm (Fin k)} {i : Idx d k}
    (hi : i = i ∘ σ) {a b : Fin k} (hab : σ.SameCycle a b) : i a = i b := by
  have hfin : ∀ n : ℕ, i ((σ ^ n) a) = i a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (congrFun hi ((σ ^ n) a)).symm.trans ih
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  exact (hfin n).symm

/-- the functions `i : Fin k → Fin d` with `i = i ∘ σ` are the functions of the cycles of `σ`:
there are `d ^ #cycles σ` of them -/
theorem card_filter_eq_comp (σ : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun i : Idx d k => i = i ∘ σ).card = d ^ numCycles σ := by
  classical
  have hq : Function.Surjective (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) :=
    Quotient.mk_surjective
  have hset : Finset.univ.filter (fun i : Idx d k => i = i ∘ σ)
      = Finset.univ.image
        (fun f : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin d =>
          f ∘ Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨Quotient.lift i (fun a b hab => eq_of_sameCycle_of_eq_comp h hab), ?_⟩
      funext m
      rfl
    · rintro ⟨f, rfl⟩
      funext m
      exact congrArg f (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
        (Equiv.Perm.SameCycle.refl σ m))).symm
  rw [hset, Finset.card_image_of_injective _ hq.injective_comp_right, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, numCycles, Nat.card_eq_fintype_card]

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
  classical
  -- the class of a point, as a nontrivial cycle or a fixed point
  let Ψ : Fin k → {c // c ∈ σ.cycleFactorsFinset} ⊕ {a // σ a = a} := fun a =>
    if h : σ a = a then Sum.inr ⟨a, h⟩
    else Sum.inl ⟨σ.cycleOf a, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2
      (Equiv.Perm.mem_support.2 h)⟩
  have hΨ : ∀ a b, Ψ a = Ψ b ↔ σ.SameCycle a b := by
    intro a b
    constructor
    · intro h
      by_cases ha : σ a = a <;> by_cases hb : σ b = b <;> simp [Ψ, ha, hb] at h
      · subst h; exact Equiv.Perm.SameCycle.refl _ _
      · have hsup : a ∈ (σ.cycleOf b).support := by
          rw [← h]
          exact Equiv.Perm.mem_support_cycleOf_iff.2 ⟨Equiv.Perm.SameCycle.refl _ _, Equiv.Perm.mem_support.2 ha⟩
        exact (Equiv.Perm.mem_support_cycleOf_iff.1 hsup).1.symm
    · intro h
      by_cases ha : σ a = a
      · have hb : σ b = b := by
          have := (h.eq_of_left ha)
          subst this; exact ha
        have : a = b := h.eq_of_left ha
        subst this
        simp [Ψ, ha]
      · have hb : σ b ≠ b := fun hb => ha (by have := h.symm.eq_of_left hb; subst this; exact hb)
        simp [Ψ, ha, hb, h.cycleOf_eq]
  have hbij : Function.Bijective (Quotient.lift Ψ (fun a b hab => (hΨ a b).2 hab) :
      Quotient (Equiv.Perm.SameCycle.setoid σ) → _) := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((hΨ _ _).1 hxy)
    · rintro (⟨c, hc⟩ | ⟨a, ha⟩)
      · obtain ⟨hcyc, hcσ⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc
        obtain ⟨a, ha⟩ := hcyc.nonempty_support
        have hne : σ a ≠ a := by
          rw [← hcσ a ha]; exact Equiv.Perm.mem_support.1 ha
        refine ⟨Quotient.mk _ a, ?_⟩
        simp [Ψ, hne]
        exact (Equiv.Perm.cycle_is_cycleOf ha hc).symm
      · exact ⟨Quotient.mk _ a, by simp [Ψ, ha]⟩
  unfold numCycles
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_subtype, Equiv.Perm.cycleType_def,
    Multiset.card_map]
  rfl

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
