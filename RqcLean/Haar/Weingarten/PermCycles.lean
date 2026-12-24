import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Cycle counts of permutations of a finite type

For a permutation `σ` of a finite type `α`, the number of cycles of `σ`, fixed points included, is
`σ.partition.parts.card` (one part per cycle of Mathlib's cycle-type partition); it is also the
cardinality of the quotient of `α` by `Equiv.Perm.SameCycle σ` (the definition of
`Rqc.Weingarten.numCycles` on `Fin k`, `Weingarten/Gram`).

## Main results

* `card_parts_partition_eq_card_cycleType_add_card_fixed`:
  `σ.partition.parts.card = σ.cycleType.card + #{a | σ a = a}`;
* `card_quotient_sameCycle`: `Nat.card (Quotient (SameCycle.setoid σ)) = σ.partition.parts.card`;
* `apply_eq_of_sameCycle_of_comp_eq`: a function `f` with `f ∘ σ = f` is constant on cycles;
  `card_fun_comp_perm_eq`: the functions `f : α → β` with `f ∘ σ = f` number
  `|β| ^ σ.partition.parts.card`, and `two_pow_card_parts_partition` (the case `β = Bool`);
* `card_parts_partition_permCongr`: the count is invariant under transport `e.permCongr σ`;
* `card_parts_partition_removeNone`: for `σ : Perm (Option α)`, deleting `none` from its cycle
  (`Equiv.removeNone σ`) loses a cycle exactly when `none` is a fixed point:
  `σ.partition.parts.card = (removeNone σ).partition.parts.card + [σ none = none]`;
* `card_isSwap`: `Fin t` has `t choose 2` transpositions.
-/

open Equiv Equiv.Perm

namespace Rqc

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- the number of cycles is the number of nontrivial cycles plus the number of fixed points -/
theorem card_parts_partition_eq_card_cycleType_add_card_fixed (σ : Perm α) :
    σ.partition.parts.card = σ.cycleType.card + (Finset.univ.filter fun a => σ a = a).card := by
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate]
  congr 1
  have h : (Finset.univ.filter fun a => σ a = a) = σ.supportᶜ := by
    ext a
    simp [mem_support]
  rw [h, Finset.card_compl]

/-- the number of cycles is the number of classes of `SameCycle σ` -/
theorem card_quotient_sameCycle (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) = σ.partition.parts.card := by
  classical
  rw [card_parts_partition_eq_card_cycleType_add_card_fixed]
  -- the class of a point, as a nontrivial cycle or a fixed point
  let Ψ : α → {c // c ∈ σ.cycleFactorsFinset} ⊕ {a // σ a = a} := fun a =>
    if h : σ a = a then Sum.inr ⟨a, h⟩
    else Sum.inl ⟨σ.cycleOf a, cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 h)⟩
  have hΨ : ∀ a b, Ψ a = Ψ b ↔ σ.SameCycle a b := by
    intro a b
    constructor
    · intro h
      by_cases ha : σ a = a <;> by_cases hb : σ b = b <;> simp [Ψ, ha, hb] at h
      · subst h; exact SameCycle.refl _ _
      · have hsup : a ∈ (σ.cycleOf b).support := by
          rw [← h]
          exact mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, mem_support.2 ha⟩
        exact (mem_support_cycleOf_iff.1 hsup).1.symm
    · intro h
      by_cases ha : σ a = a
      · have : a = b := h.eq_of_left ha
        subst this
        simp [Ψ, ha]
      · have hb : σ b ≠ b := fun hb => ha (by have := h.symm.eq_of_left hb; subst this; exact hb)
        simp [Ψ, ha, hb, h.cycleOf_eq]
  have hbij : Function.Bijective (Quotient.lift Ψ (fun a b hab => (hΨ a b).2 hab) :
      Quotient (SameCycle.setoid σ) → _) := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((hΨ _ _).1 hxy)
    · rintro (⟨c, hc⟩ | ⟨a, ha⟩)
      · obtain ⟨hcyc, hcσ⟩ := mem_cycleFactorsFinset_iff.1 hc
        obtain ⟨a, ha⟩ := hcyc.nonempty_support
        have hne : σ a ≠ a := by
          rw [← hcσ a ha]; exact mem_support.1 ha
        refine ⟨Quotient.mk _ a, ?_⟩
        simp [Ψ, hne]
        exact (cycle_is_cycleOf ha hc).symm
      · exact ⟨Quotient.mk _ a, by simp [Ψ, ha]⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_subtype, cycleType_def,
    Multiset.card_map]
  rfl

omit [DecidableEq α] in
/-- a function `f` with `f ∘ σ = f` is constant on the cycles of `σ` -/
theorem apply_eq_of_sameCycle_of_comp_eq {β : Type*} {σ : Perm α} {f : α → β} (hf : f ∘ σ = f)
    {a b : α} (h : σ.SameCycle a b) : f a = f b := by
  have hfin : ∀ n : ℕ, f ((σ ^ n) a) = f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact (congrFun hf ((σ ^ n) a)).trans ih
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact (hfin n).symm

/-- the functions `f : α → β` with `f ∘ σ = f` are the functions of the cycles of `σ`: there are
`|β| ^ #cycles σ` of them -/
theorem card_fun_comp_perm_eq {β : Type*} [Fintype β] [DecidableEq β] (σ : Perm α) :
    Fintype.card {f : α → β // f ∘ σ = f} = Fintype.card β ^ σ.partition.parts.card := by
  classical
  have hq : Function.Surjective (Quotient.mk (SameCycle.setoid σ)) := Quotient.mk_surjective
  rw [← card_quotient_sameCycle, Nat.card_eq_fintype_card, ← Fintype.card_fun]
  refine (Fintype.card_of_bijective (f := fun g : Quotient (SameCycle.setoid σ) → β =>
    (⟨g ∘ Quotient.mk _, funext fun x => congrArg g (Quotient.sound
      (sameCycle_apply_left.mpr (SameCycle.refl σ x)))⟩ : {f : α → β // f ∘ σ = f})) ⟨?_, ?_⟩).symm
  · intro g₁ g₂ h
    exact hq.injective_comp_right (congrArg Subtype.val h)
  · rintro ⟨f, hf⟩
    exact ⟨Quotient.lift f (fun a b hab => apply_eq_of_sameCycle_of_comp_eq hf hab), rfl⟩

theorem two_pow_card_parts_partition (σ : Perm α) :
    2 ^ σ.partition.parts.card = Fintype.card {f : α → Bool // f ∘ σ = f} := by
  rw [card_fun_comp_perm_eq, Fintype.card_bool]

/-- the number of cycles is invariant under transport along an equivalence -/
theorem card_parts_partition_permCongr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (σ : Perm α) : (e.permCongr σ).partition.parts.card = σ.partition.parts.card := by
  apply Nat.pow_right_injective (le_refl 2)
  simp only [two_pow_card_parts_partition]
  refine Fintype.card_congr
    { toFun := fun f => ⟨f.1 ∘ e, ?_⟩
      invFun := fun f => ⟨f.1 ∘ e.symm, ?_⟩
      left_inv := fun f => Subtype.ext (funext fun x => by simp)
      right_inv := fun f => Subtype.ext (funext fun x => by simp) }
  · funext x
    simpa [Equiv.permCongr_apply] using congrFun f.2 (e x)
  · funext x
    simpa [Equiv.permCongr_apply] using congrFun f.2 (e.symm x)

/-- deleting `none` from its cycle: `σ` and `removeNone σ` have the same cycles, except that a
fixed point `none` of `σ` is a cycle of its own -/
theorem card_parts_partition_removeNone (σ : Perm (Option α)) :
    σ.partition.parts.card =
      (Perm.partition (removeNone σ)).parts.card + if σ none = none then 1 else 0 := by
  apply Nat.pow_right_injective (le_refl 2)
  simp only [pow_add, two_pow_card_parts_partition]
  set τ : Perm α := removeNone σ
  -- restriction of an invariant function to `α`
  have hres : ∀ f : Option α → Bool, f ∘ σ = f → (f ∘ some) ∘ τ = f ∘ some := by
    intro f hf
    funext x
    have h1 : ∀ y, f (σ y) = f y := fun y => congrFun hf y
    simp only [Function.comp_apply]
    rcases h : σ (some x) with _ | m
    · rw [removeNone_none σ h, h1, ← h, h1]
    · rw [removeNone_some σ ⟨m, h⟩, h, ← h, h1]
  by_cases hfix : σ none = none
  · have key : ∀ x, σ (some x) = some (τ x) := by
      intro x
      have hne : σ (some x) ≠ none := fun h => Option.some_ne_none x (σ.injective (h.trans hfix.symm))
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hne
      exact (removeNone_some σ ⟨m, hm⟩).symm
    simp only [hfix, ↓reduceIte, pow_one]
    rw [← Fintype.card_bool, ← Fintype.card_prod]
    refine Fintype.card_congr (show {f : Option α → Bool // f ∘ σ = f} ≃
        ({h : α → Bool // h ∘ τ = h} × Bool) from
      { toFun := fun f => (⟨f.1 ∘ some, hres f.1 f.2⟩, f.1 none)
        invFun := fun p => ⟨fun o => o.elim p.2 p.1.1, ?_⟩
        left_inv := fun f => Subtype.ext (funext fun o => by cases o <;> rfl)
        right_inv := fun p => rfl })
    funext o
    cases o with
    | none => simp [hfix]
    | some x => simpa [key] using congrFun p.1.2 x
  · simp only [hfix, ↓reduceIte, pow_zero, mul_one]
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hfix
    have key : ∀ x, σ (some x) = none → τ x = j := fun x h =>
      Option.some_injective _ ((removeNone_none σ h).trans hj)
    refine Fintype.card_congr (show {f : Option α → Bool // f ∘ σ = f} ≃
        {h : α → Bool // h ∘ τ = h} from
      { toFun := fun f => ⟨f.1 ∘ some, hres f.1 f.2⟩
        invFun := fun h => ⟨fun o => o.elim (h.1 j) h.1, ?_⟩
        left_inv := fun f => Subtype.ext (funext fun o => by
          cases o with
          | none =>
            show f.1 (some j) = f.1 none
            rw [← hj]; exact congrFun f.2 none
          | some x => rfl)
        right_inv := fun h => rfl })
    funext o
    cases o with
    | none => simp [hj]
    | some x =>
      rcases hx : σ (some x) with _ | m
      · simp only [Function.comp_apply, hx, Option.elim_none, Option.elim_some]
        rw [← key x hx]; exact congrFun h.2 x
      · simp only [Function.comp_apply, hx, Option.elim_some]
        have : τ x = m := Option.some_injective _ ((removeNone_some σ ⟨m, hx⟩).trans hx)
        rw [← this]; exact congrFun h.2 x

/-- `Fin t` has `t choose 2` transpositions. -/
theorem card_isSwap (t : ℕ) [Fintype {τ : Perm (Fin t) // τ.IsSwap}] :
    Fintype.card {τ : Perm (Fin t) // τ.IsSwap} = t.choose 2 := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun τ : Perm (Fin t) => Perm.isSwap_iff_cycleType),
    Fintype.card_subtype, Perm.card_of_cycleType]
  rcases lt_or_ge t 2 with h | h
  · rw [ite_eq_right (by simp; omega), Nat.choose_eq_zero_of_lt h]
  · rw [ite_eq_left (by simp [h]), Nat.choose_eq_factorial_div_factorial h]
    simp [mul_comm]

end Rqc
