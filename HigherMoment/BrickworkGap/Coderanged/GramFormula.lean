import BrickworkGap.Coderanged.Statement

/-!
# The Gram matrix of permutation states

Proves `GramFormula` (L298 of arXiv 2411.13739): `⟨σ|τ⟩ = q^{-|σ⁻¹τ|}`, i.e.
`gram1 q t σ τ = q ^ c(σ⁻¹τ) / q ^ t` where `c` is the number of cycles including fixed points.
The key step is `card_fun_comp_perm_eq`: for `π : Perm α` the functions `f : α → β` with `f ∘ π = f`
are the functions constant on cycles, so there are `|β| ^ c(π)` of them.
-/

open Equiv Matrix

noncomputable section

namespace BrickworkGap

namespace GramAux

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Labels for the cycles of `π`, fixed points included: non-trivial cycles and fixed points. -/
abbrev CycleClass (π : Perm α) : Type _ :=
  {c : Perm α // c ∈ π.cycleFactorsFinset} ⊕ {x : α // π x = x}

/-- The label of the cycle of `π` containing `x`. -/
def cycleClass (π : Perm α) (x : α) : CycleClass π :=
  if h : π x = x then Sum.inr ⟨x, h⟩
  else Sum.inl ⟨π.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 h)⟩

theorem cycleClass_eq_iff (π : Perm α) {x y : α} :
    cycleClass π x = cycleClass π y ↔ π.SameCycle x y := by
  constructor
  · intro h
    unfold cycleClass at h
    by_cases hx : π x = x <;> by_cases hy : π y = y <;> simp [hx, hy] at h
    · subst h; exact Perm.SameCycle.rfl
    · have h1 : π.cycleOf x x = π x := Perm.cycleOf_apply_self π x
      rw [h, Perm.cycleOf_apply] at h1
      by_cases hs : π.SameCycle y x
      · exact hs.symm
      · simp only [hs, ite_false] at h1
        exact absurd h1.symm hx
  · intro h
    unfold cycleClass
    by_cases hx : π x = x
    · have hy : π y = y := h.apply_eq_self_iff.1 hx
      have := h.eq_of_left hx
      subst this
      simp [hx]
    · have hy : π y ≠ y := fun hy => hx (h.apply_eq_self_iff.2 hy)
      simp [hx, hy, h.cycleOf_eq]

theorem cycleClass_surjective (π : Perm α) : Function.Surjective (cycleClass π) := by
  rintro (⟨c, hc⟩ | ⟨x, hx⟩)
  · obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
    have hπ : π a ≠ a := by
      rw [← (Perm.mem_cycleFactorsFinset_iff.1 hc).2 a ha]
      exact Perm.mem_support.1 ha
    refine ⟨a, ?_⟩
    simp [cycleClass, hπ, Perm.cycle_is_cycleOf ha hc]
  · exact ⟨x, by simp [cycleClass, hx]⟩

theorem card_cycleClass (π : Perm α) :
    Fintype.card (CycleClass π) = π.partition.parts.card := by
  rw [Fintype.card_sum, Fintype.card_coe, Perm.parts_partition, Multiset.card_add,
    Multiset.card_replicate, Perm.cycleType_def, Multiset.card_map]
  congr 1
  rw [Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x => π x = x)
  have h2 : π.support = Finset.univ.filter fun x => ¬ π x = x := by ext; simp
  rw [h2]
  rw [Finset.card_univ] at h
  omega

omit [DecidableEq α] in
/-- A function with `f ∘ π = f` is constant on the cycles of `π`. -/
theorem fun_eq_of_sameCycle {β : Type*} {π : Perm α} {f : α → β} (hf : f ∘ π = f) {x y : α}
    (h : π.SameCycle x y) : f x = f y := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction i with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (congrFun hf _).symm

end Counting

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

/-- The number of functions `f : α → β` with `f ∘ π = f` is `|β| ^ c(π)`, where `c(π)` is the
number of cycles of `π` including fixed points (the number of parts of `π.partition`). -/
theorem card_fun_comp_perm_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (π : Perm α) :
    Fintype.card {f : α → β // f ∘ π = f} = Fintype.card β ^ π.partition.parts.card := by
  rw [← GramAux.card_cycleClass, ← Fintype.card_fun]
  refine (Fintype.card_of_bijective (f := fun g : GramAux.CycleClass π → β =>
    (⟨g ∘ GramAux.cycleClass π, ?_⟩ : {f : α → β // f ∘ π = f})) ⟨?_, ?_⟩).symm
  · rename_i g
    funext x
    simp only [Function.comp_apply]
    rw [(GramAux.cycleClass_eq_iff π).2 (Perm.sameCycle_apply_left.2 Perm.SameCycle.rfl)]
  · intro g₁ g₂ h
    exact (GramAux.cycleClass_surjective π).injective_comp_right (congrArg Subtype.val h)
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ Function.surjInv (GramAux.cycleClass_surjective π), Subtype.ext (funext fun x => ?_)⟩
    simp only [Function.comp_apply]
    exact GramAux.fun_eq_of_sameCycle hf
      ((GramAux.cycleClass_eq_iff π).1 (Function.surjInv_eq (GramAux.cycleClass_surjective π) _))

/-- Normalization check (L298): `⟨σ|τ⟩ = q^{c(σ⁻¹τ) - t} = q^{-|σ⁻¹τ|}`. -/
theorem gramFormula : GramFormula := by
  intro q t _ σ τ
  rw [GramAux.gram1_eq_card, card_fun_comp_perm_eq, GramAux.sqrt_inv_pow_sq, div_eq_mul_inv]
  simp

end BrickworkGap
