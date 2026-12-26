import PathGap.Sector.QuarticTotal

/-!
# The second moments and the swap

For a `UnitFamily d v L` with legs of dimension `a` and `n` and the second moments
`s j k l m = ∑_{ab} d a b j k (d b a l m v)` let `D = ∑ ⟨s j k l m, s l k j m⟩`, the expectation of the swap.

* `UnitFamily.second_symm`: `s j k l m = s l m j k`;
* `UnitFamily.swap_contr`: `D` in terms of the contractions `∑ⱼ d a b k j (d c e j m v)` and
  `∑ⱼ d a b j m (d c e k j v)`;
* `UnitFamily.swap_ge`: `D ≥ a L − ∑ ‖∑ⱼ quad a b c e k j j m‖²`;
* `UnitFamily.swap_ge_quad`: `D ≥ a L − (n / 2) ∑ ‖quad‖²`.
-/

noncomputable section

namespace PathGap

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma quad_antisymm_right (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) :
    quad d v a b c e j k l m = - quad d v a b c e l m j k := by
  simp only [quad]; module

namespace UnitFamily

variable {d : α → α → β → β → W →ₗ[ℂ] W} {v : W} {L : ℝ}

/-- The second moments are symmetric. -/
theorem second_symm (h : UnitFamily d v L) (j k l m : β) : second d v j k l m = second d v l m j k := by
  rw [← sub_eq_zero]
  have h1 : second d v l m j k = ∑ a, ∑ b, d b a l m (d a b j k v) := Finset.sum_comm
  rw [h1, second]
  simp only [← Finset.sum_sub_distrib, h.comm, ite_true]
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => if k = l then d a a j m v else 0)]
  have h2 : ∀ (p : Prop) [Decidable p] (j k : β), ∑ a, (if p then d a a j k v else 0) = 0 := by
    intro p _ j k
    split_ifs
    · exact h.left j k
    · simp
  simp only [h2, Finset.sum_const_zero, sub_zero]

/-- The first contraction `∑ⱼ d a b k j (d c e j m v)`. -/
def _root_.PathGap.contrA (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (k m : β) : W :=
  ∑ j, d a b k j (d c e j m v)

/-- The second contraction `∑ⱼ d a b j m (d c e k j v)`. -/
def _root_.PathGap.contrB (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (k m : β) : W :=
  ∑ j, d a b j m (d c e k j v)

/-- The exchange of the two contractions. -/
theorem contrA_sub_contrB (h : UnitFamily d v L) (a b c e k m) : contrA d v a b c e k m - contrB d v c e a b k m =
    ((Fintype.card β : ℝ) : ℂ) • (if b = c then d a e k m v else 0) := by
  simp only [contrA, contrB, ← Finset.sum_sub_distrib, h.comm, ite_true]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have h1 : ∑ j, (if e = a then if m = k then d c b j j v else 0 else 0) = 0 := by
    split_ifs
    · exact h.right c b
    · simp
    · simp
  rw [h1, sub_zero, ← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
/-- The contraction of `quad` in terms of `contrA` and `contrB`. -/
theorem sum_quad_contract (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (k m : β) :
    ∑ j, quad d v a b c e k j j m = ((1 / 4 : ℝ) : ℂ) •
      (contrA d v a b c e k m - contrA d v c e a b k m - contrB d v a b c e k m + contrB d v c e a b k m) := by
  simp only [quad, contrA, contrB, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The cubic sums that appear in the exchange of the middle operators. -/
theorem cubic_eq (h : UnitFamily d v L) (p q : α) (l m : β) :
    ∑ r, ∑ j, d q r j m (d r p l j v) = ∑ r, ∑ j, d r p l j (d q r j m v) := by
  rw [← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib, h.comm, ite_true]
  simp only [Finset.sum_sub_distrib]
  have h1 : ∑ j, (if m = l then d q p j j v else 0) = 0 := by
    split_ifs
    · exact h.right q p
    · simp
  have h2 : ∑ r, ∑ _j : β, (if p = q then d r r l m v else 0) = 0 := by
    rw [Finset.sum_comm]
    split_ifs
    · simp [h.left]
    · simp
  simp only [h1, h2, Finset.sum_const_zero, sub_zero]

/-- The commutator terms for the first way of writing the expectation of the swap. -/
theorem sum_middle_swapA (h : UnitFamily d v L) (p q : α) (l m : β) :
    ∑ r, ∑ s, ∑ j, ∑ k, ((if p = r then if j = l then d q s k k (d s r j m v) else 0 else 0)
        - (if s = q then d r p l j (d s r j m v) else 0))
      = ((Fintype.card α : ℝ) : ℂ) • d q p l m v
        - ((Fintype.card β : ℝ) : ℂ) • ∑ r, ∑ j, d r p l j (d q r j m v) := by
  simp only [Finset.sum_sub_distrib]
  congr 1
  · have h1 : ∀ r s j, ∑ k, (if p = r then if j = l then d q s k k (d s r j m v) else 0 else 0) =
        if p = r then if j = l then d q r j m v - (if r = q then d s s j m v else 0) else 0 else 0 := by
      intro r s j
      split_ifs <;> simp [h.trace_right, *]
    simp only [h1, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_sub_distrib, h.left, ite_self, sub_zero, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]
  · simp only [Finset.sum_const, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.card_univ, ← Finset.smul_sum, smul_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]

/-- The commutator terms for the second way of writing the expectation of the swap. -/
theorem sum_middle_swapB (h : UnitFamily d v L) (p q : α) (l m : β) :
    ∑ r, ∑ s, ∑ j, ∑ k, ((if p = r then d q s k m (d s r l k v) else 0)
        - (if s = q then if m = k then d r p j j (d s r l k v) else 0 else 0))
      = ((Fintype.card α : ℝ) : ℂ) • d q p l m v
        + ((Fintype.card β : ℝ) : ℂ) • ∑ r, ∑ j, d q r j m (d r p l j v) := by
  simp only [Finset.sum_sub_distrib]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · simp only [Finset.sum_const, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.card_univ, ← Finset.smul_sum, smul_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]
  · have h1 : ∀ r s, ∑ j, ∑ k, (if s = q then if m = k then d r p j j (d s r l k v) else 0 else 0) =
        if s = q then (if p = s then d r r l m v else 0) - d s p l m v else 0 := by
      intro r s
      rw [Finset.sum_comm]
      by_cases hs : s = q
      · subst hs; simp [h.trace_right]
      · simp [hs]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => h1 r s]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
      Finset.sum_const_zero, h.left, ite_self, zero_sub, neg_neg, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]

/-- The expectation of the swap written in two ways, before the exchange of the middle operators. -/
theorem two_swap (h : UnitFamily d v L) :
    2 * ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v l k j m) =
      ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v l k j m)
        + ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v j m l k) := by
  rw [two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [h.second_symm l k j m]

/-- The first way of writing the expectation of the swap. -/
theorem swapA (h : UnitFamily d v L) :
    ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v l k j m) =
      ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ip (contrA d v a b c e k m) (contrA d v c e a b k m)
        + ∑ a, ∑ b, ∑ l, ∑ m, ip (d b a l m v) (((Fintype.card α : ℝ) : ℂ) • d b a l m v
          - ((Fintype.card β : ℝ) : ℂ) • ∑ r, ∑ j, d r a l j (d b r j m v)) := by
  have h1 : ∀ j k l m, ip (second d v j k l m) (second d v l k j m) = ∑ a, ∑ b, ∑ c, ∑ e,
      (ip (d e c k l (d b a l m v)) (d b a k j (d e c j m v)) + ip (d b a l m v)
        ((if a = c then if j = l then d b e k k (d e c j m v) else 0 else 0)
          - (if e = b then d c a l j (d e c j m v) else 0))) := by
    intro j k l m
    simp only [second, ip_sum_left]
    simp only [ip_sum_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => ?_
    rw [h.move]; simp
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.2.2.2, p.2.2.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.1, p.2.1,
        p.2.2.2.1, p.2.2.1, p.1), fun q => (q.2.2.2.2.2.2.2, q.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.1,
        q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ :
        β × β × β × β × α × α × α × α ≃ α × α × α × α × β × β × β × β)
      (fun p => ip (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.1 p.2.2.1 (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v))
        (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.1 p.1 (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.1 p.2.2.2.1 v)))
      (fun q => ip (d q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.1 (d q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.1 v))
        (d q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.2 (d q.1 q.2.1 q.2.2.2.2.2.2.2 q.2.2.2.2.2.1 v)))
      (fun _ => rfl)
    simp only [Fintype.sum_prod_type] at h2
    rw [h2]
    simp only [contrA, ip_sum_left]
    simp only [ip_sum_right]
  · have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1,
        p.2.2.2.2.2.2.2, p.1, p.2.1), fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.1, p.2.1,
        p.2.2.2.2.1, p.2.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ :
        β × β × β × β × α × α × α × α ≃ α × α × β × β × α × α × β × β)
      (fun p => ip (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v)
        ((if p.2.2.2.2.1 = p.2.2.2.2.2.2.1 then if p.1 = p.2.2.1 then d p.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.1 p.2.1
            (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.1 p.2.2.2.1 v) else 0 else 0)
          - (if p.2.2.2.2.2.2.2 = p.2.2.2.2.2.1 then d p.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.1
            (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.1 p.2.2.2.1 v) else 0)))
      (fun q => ip (d q.2.1 q.1 q.2.2.1 q.2.2.2.1 v)
        ((if q.1 = q.2.2.2.2.1 then if q.2.2.2.2.2.2.1 = q.2.2.1 then d q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2
            q.2.2.2.2.2.2.2 (d q.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.1 v) else 0 else 0)
          - (if q.2.2.2.2.2.1 = q.2.1 then d q.2.2.2.2.1 q.1 q.2.2.1 q.2.2.2.2.2.2.1
            (d q.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.1 v) else 0)))
      (fun _ => rfl)
    simp only [Fintype.sum_prod_type] at h2
    rw [h2]
    simp only [← ip_sum_right, h.sum_middle_swapA]

/-- The second way of writing the expectation of the swap. -/
theorem swapB (h : UnitFamily d v L) :
    ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v j m l k) =
      ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ip (contrB d v a b c e k m) (contrB d v c e a b k m)
        + ∑ a, ∑ b, ∑ l, ∑ m, ip (d b a l m v) (((Fintype.card α : ℝ) : ℂ) • d b a l m v
          + ((Fintype.card β : ℝ) : ℂ) • ∑ r, ∑ j, d b r j m (d r a l j v)) := by
  have h1 : ∀ j k l m, ip (second d v j k l m) (second d v j m l k) = ∑ a, ∑ b, ∑ c, ∑ e,
      (ip (d e c m j (d b a l m v)) (d b a k j (d e c l k v)) + ip (d b a l m v)
        ((if a = c then d b e k m (d e c l k v) else 0)
          - (if e = b then if m = k then d c a j j (d e c l k v) else 0 else 0))) := by
    intro j k l m
    simp only [second, ip_sum_left]
    simp only [ip_sum_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => ?_
    rw [h.move]; simp
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.2.2.2, p.2.2.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.1,
        p.1, p.2.2.2.1, p.2.1), fun q => (q.2.2.2.2.2.1, q.2.2.2.2.2.2.2, q.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.1,
        q.2.2.1, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ :
        β × β × β × β × α × α × α × α ≃ α × α × α × α × β × β × β × β)
      (fun p => ip (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.2.1 p.1 (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v))
        (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.1 p.1 (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.1 p.2.1 v)))
      (fun q => ip (d q.1 q.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.1 (d q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.1 v))
        (d q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.2.2 q.2.2.2.2.2.1 (d q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.2 v)))
      (fun _ => rfl)
    simp only [Fintype.sum_prod_type] at h2
    rw [h2]
    simp only [contrB, ip_sum_left]
    simp only [ip_sum_right]
  · have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1,
        p.2.2.2.2.2.2.2, p.1, p.2.1), fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.1, p.2.1,
        p.2.2.2.2.1, p.2.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ :
        β × β × β × β × α × α × α × α ≃ α × α × β × β × α × α × β × β)
      (fun p => ip (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v)
        ((if p.2.2.2.2.1 = p.2.2.2.2.2.2.1 then d p.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.1 p.2.2.2.1
            (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.1 p.2.1 v) else 0)
          - (if p.2.2.2.2.2.2.2 = p.2.2.2.2.2.1 then if p.2.2.2.1 = p.2.1 then d p.2.2.2.2.2.2.1 p.2.2.2.2.1 p.1 p.1
            (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.1 p.2.1 v) else 0 else 0)))
      (fun q => ip (d q.2.1 q.1 q.2.2.1 q.2.2.2.1 v)
        ((if q.1 = q.2.2.2.2.1 then d q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2 q.2.2.2.1
            (d q.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.2 v) else 0)
          - (if q.2.2.2.2.2.1 = q.2.1 then if q.2.2.2.1 = q.2.2.2.2.2.2.2 then d q.2.2.2.2.1 q.1 q.2.2.2.2.2.2.1
            q.2.2.2.2.2.2.1 (d q.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.2 v) else 0 else 0)))
      (fun _ => rfl)
    simp only [Fintype.sum_prod_type] at h2
    rw [h2]
    simp only [← ip_sum_right, h.sum_middle_swapB]

/-- The expectation of the swap in terms of the two contractions. -/
theorem swap_contr (h : UnitFamily d v L) :
    ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v l k j m) = Fintype.card α * L +
      ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, (ip (contrA d v a b c e k m) (contrA d v c e a b k m)
        + ip (contrB d v a b c e k m) (contrB d v c e a b k m)) / 2 := by
  have h1 := h.two_swap
  have hN : ∑ a, ∑ b, ∑ l, ∑ m, ip (d b a l m v) (d b a l m v) = L := by
    rw [Finset.sum_comm]; exact h.sum_pp
  have h2 := h.swapA
  have h3 := h.swapB
  simp only [h.cubic_eq] at h3
  simp only [ip_sub_right, ip_add_right, ip_smul_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hN] at h2 h3
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- The lower bound on the expectation of the swap. -/
theorem swap_ge (h : UnitFamily d v L) :
    Fintype.card α * L - ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ‖∑ j, quad d v a b c e k j j m‖ ^ 2 ≤
      ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v l k j m) := by
  have hg : ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m,
      ip (if b = c then d a e k m v else 0) (if e = a then d c b k m v else 0) = 0 := by
    have h1 : ∀ a b c e k m, ip (if b = c then d a e k m v else 0) (if e = a then d c b k m v else 0) =
        if b = c then if e = a then ip (d a e k m v) (d c b k m v) else 0 else 0 := by
      intro a b c e k m
      rw [ip_ite_left, ip_ite_right]
    simp only [h1, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun m _ => h.sum_left_ip _ _ _
  have key : ∀ a b c e k m, (ip (contrA d v a b c e k m) (contrA d v c e a b k m)
        + ip (contrB d v a b c e k m) (contrB d v c e a b k m)) / 2 =
      1 / 16 * ‖contrA d v a b c e k m + contrB d v a b c e k m + contrA d v c e a b k m + contrB d v c e a b k m‖ ^ 2
      - ‖∑ j, quad d v a b c e k j j m‖ ^ 2 + (Fintype.card β : ℝ) ^ 2 / 4 *
        ip (if b = c then d a e k m v else 0) (if e = a then d c b k m v else 0) := by
    intro a b c e k m
    have e1 := h.contrA_sub_contrB a b c e k m
    have e2 := h.contrA_sub_contrB c e a b k m
    have e3 : (Fintype.card β : ℝ) ^ 2 * ip (if b = c then d a e k m v else 0) (if e = a then d c b k m v else 0) =
        ip (contrA d v a b c e k m - contrB d v c e a b k m) (contrA d v c e a b k m - contrB d v a b c e k m) := by
      rw [e1, e2, ip_smul_left, ip_smul_right]; ring
    rw [sum_quad_contract, ← ip_self, ← ip_self, ip_smul_left, ip_smul_right, div_mul_eq_mul_div (_ ^ 2) 4, e3]
    generalize contrA d v a b c e k m = x1
    generalize contrA d v c e a b k m = x2
    generalize contrB d v a b c e k m = x3
    generalize contrB d v c e a b k m = x4
    simp only [ip_add_left, ip_sub_left, ip_add_right, ip_sub_right]
    rw [ip_comm x2 x1, ip_comm x3 x1, ip_comm x4 x1, ip_comm x3 x2, ip_comm x4 x2, ip_comm x4 x3]; ring
  have hpos : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m,
      ‖contrA d v a b c e k m + contrB d v a b c e k m + contrA d v c e a b k m + contrB d v c e a b k m‖ ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg
      fun e _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => sq_nonneg _
  rw [h.swap_contr]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hg]
  linarith

/-- The lower bound on the expectation of the swap, in terms of the squared norm of `quad`. -/
theorem swap_ge_quad [Nonempty β] (h : UnitFamily d v L) :
    Fintype.card α * L - (Fintype.card β : ℝ) / 2 * sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2) ≤
      ∑ j, ∑ k, ∑ l, ∑ m, ip (second d v j k l m) (second d v l k j m) := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ‖∑ j, quad d v a b c e k j j m‖ ^ 2 ≤
      (Fintype.card β : ℝ) / 2 * sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2) := by
    calc _ ≤ ∑ a, ∑ b, ∑ c, ∑ e, (Fintype.card β : ℝ) / 2 * ∑ j, ∑ k, ∑ l, ∑ m, ‖quad d v a b c e j k l m‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
            Finset.sum_le_sum fun e _ =>
              sum_contract_le (f := quad d v a b c e) fun j k l m => quad_antisymm_right d v a b c e j k l m
      _ = _ := by simp only [sum8, ← Finset.mul_sum]
  exact (sub_le_sub_left h1 _).trans h.swap_ge

end UnitFamily

end PathGap

end
