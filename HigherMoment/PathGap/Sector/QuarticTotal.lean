import PathGap.Sector.QuarticProj

/-!
# The total of the second moments

For a `UnitFamily d v L` with legs of dimension `a` and `n` let `s j k l m = ∑_{ab} d a b j k (d b a l m v)` and let
`quad a b c e j k l m` be the part of `d a b j k (d c e l m v)` that is antisymmetric under the exchange of `(a,b)` and
`(c,e)` and under the exchange of `(j,k)` and `(l,m)`.

* `UnitFamily.sum_sq_second`: `∑ ‖s‖² = G + 2 a n L`, where `G` is the sum of the inner products of
  `d a b j k (d c e l m v)` and `d c e j k (d a b l m v)`;
* `UnitFamily.sum_sq_quad`: `∑ ‖quad‖² = (L² − ∑ ‖s‖²) / 2 + (3/4) a n L`;
* `UnitFamily.sum_quad_left`, `UnitFamily.sum_quad_right`: the traces of `quad` over one leg.
-/

noncomputable section

namespace PathGap

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `∑_{ab} d a b j k (d b a l m v)`. -/
def second (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (j k l m : β) : W := ∑ a, ∑ b, d a b j k (d b a l m v)

/-- The doubly antisymmetric part of `d a b j k (d c e l m v)`. -/
def quad (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) : W :=
  ((1 / 4 : ℝ) : ℂ) • (d a b j k (d c e l m v) - d c e j k (d a b l m v) - d a b l m (d c e j k v)
    + d c e l m (d a b j k v))

/-- The sum over eight indices, four in each leg. -/
def sum8 (f : α → α → α → α → β → β → β → β → ℝ) : ℝ := ∑ a, ∑ b, ∑ c, ∑ e, ∑ j, ∑ k, ∑ l, ∑ m, f a b c e j k l m

omit [DecidableEq α] [DecidableEq β] in
lemma sum8_swap_left (f : α → α → α → α → β → β → β → β → ℝ) :
    sum8 (fun a b c e j k l m => f c e a b j k l m) = sum8 f := by
  unfold sum8
  have := Fintype.sum_equiv (⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
    fun _ => rfl, fun _ => rfl⟩ : α × α × α × α ≃ α × α × α × α)
    (fun p => ∑ j, ∑ k, ∑ l, ∑ m, f p.2.2.1 p.2.2.2 p.1 p.2.1 j k l m)
    (fun p => ∑ j, ∑ k, ∑ l, ∑ m, f p.1 p.2.1 p.2.2.1 p.2.2.2 j k l m) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using this

omit [DecidableEq α] [DecidableEq β] in
lemma sum8_swap_right (f : α → α → α → α → β → β → β → β → ℝ) :
    sum8 (fun a b c e j k l m => f a b c e l m j k) = sum8 f := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e _ => ?_
  have := Fintype.sum_equiv (⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1),
    fun _ => rfl, fun _ => rfl⟩ : β × β × β × β ≃ β × β × β × β)
    (fun p => f a b c e p.2.2.1 p.2.2.2 p.1 p.2.1)
    (fun p => f a b c e p.1 p.2.1 p.2.2.1 p.2.2.2) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using this

omit [DecidableEq α] [DecidableEq β] in
lemma sum8_add (f g : α → α → α → α → β → β → β → β → ℝ) :
    sum8 (fun a b c e j k l m => f a b c e j k l m + g a b c e j k l m) = sum8 f + sum8 g := by
  simp only [sum8, Finset.sum_add_distrib]

omit [DecidableEq α] [DecidableEq β] in
lemma sum8_sub (f g : α → α → α → α → β → β → β → β → ℝ) :
    sum8 (fun a b c e j k l m => f a b c e j k l m - g a b c e j k l m) = sum8 f - sum8 g := by
  simp only [sum8, Finset.sum_sub_distrib]

omit [DecidableEq α] [DecidableEq β] in
lemma sum8_mul (r : ℝ) (f : α → α → α → α → β → β → β → β → ℝ) :
    sum8 (fun a b c e j k l m => r * f a b c e j k l m) = r * sum8 f := by
  simp only [sum8, Finset.mul_sum]

namespace UnitFamily

variable {d : α → α → β → β → W →ₗ[ℂ] W} {v : W} {L : ℝ}

/-- `∑ ‖d a b j k (d c e l m v)‖² = L²`. -/
theorem sum_sq_prod (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (d a b j k (d c e l m v)) (d a b j k (d c e l m v))) = L ^ 2 := by
  have h1 : ∀ c e l m, ∑ a, ∑ b, ∑ j, ∑ k, ip (d a b j k (d c e l m v)) (d a b j k (d c e l m v))
      = L * ‖d c e l m v‖ ^ 2 := by
    intro c e l m
    have hc := h.cas' c e l m
    rw [← ip_self]
    generalize d c e l m v = x at hc ⊢
    simp only [h.adj, ← ip_sum_right, hc, ip_smul_right]
  have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.1,
      p.2.2.2.2.1, p.2.2.2.2.2.1), fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.1, p.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ :
      α × α × α × α × β × β × β × β ≃ α × α × β × β × α × α × β × β)
    (fun p => ip (d p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 (d p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 v))
      (d p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 (d p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 v)))
    (fun q => ip (d q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 (d q.1 q.2.1 q.2.2.1 q.2.2.2.1 v))
      (d q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 (d q.1 q.2.1 q.2.2.1 q.2.2.2.1 v)))
    (fun _ => rfl)
  simp only [Fintype.sum_prod_type] at h2
  rw [sum8, h2]
  simp only [h1, ← Finset.mul_sum, h.sum_norm]
  ring

/-- The commutator terms in `sum_sq_second`. -/
theorem sum_middle (h : UnitFamily d v L) (a b : α) (l m : β) :
    ∑ c, ∑ e, ∑ j, ∑ k,
        ((if a = c then d b e k k (d e c l m v) else 0) - (if e = b then d c a j j (d e c l m v) else 0))
      = (((2 * (Fintype.card α * Fintype.card β) : ℝ)) : ℂ) • d b a l m v := by
  have h1 : ∀ c e, ∑ k, (if a = c then d b e k k (d e c l m v) else 0)
      = if a = c then d b c l m v - (if c = b then d e e l m v else 0) else 0 := by
    intro c e
    by_cases h1 : a = c
    · subst h1; simp [h.trace_right]
    · simp [h1]
  have h2 : ∀ c e, ∑ j, (if e = b then d c a j j (d e c l m v) else 0)
      = if e = b then (if a = e then d c c l m v else 0) - d e a l m v else 0 := by
    intro c e
    by_cases h1 : e = b
    · subst h1; simp [h.trace_right]
    · simp [h1]
  simp only [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
    ← Finset.smul_sum, h2, h.left, Finset.mem_univ, ite_true, Finset.card_univ, ite_self, smul_zero]
  simp only [← Nat.cast_smul_eq_nsmul ℂ, zero_sub, sub_zero, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
  congr 1
  push_cast; ring

/-- The total of the second moments, before the exchange of the two middle operators is undone. -/
theorem sum_sq_second (h : UnitFamily d v L) :
    ∑ j, ∑ k, ∑ l, ∑ m, ‖second d v j k l m‖ ^ 2 =
      sum8 (fun a b c e j k l m => ip (d a b j k (d c e l m v)) (d c e j k (d a b l m v)))
        + 2 * (Fintype.card α * Fintype.card β) * L := by
  have h1 : ∀ j k l m, ‖second d v j k l m‖ ^ 2 = ∑ a, ∑ b, ∑ c, ∑ e,
      (ip (d e c k j (d b a l m v)) (d b a k j (d e c l m v)) + ip (d b a l m v)
        ((if a = c then d b e k k (d e c l m v) else 0) - (if e = b then d c a j j (d e c l m v) else 0))) := by
    intro j k l m
    rw [← ip_self, second]
    simp only [ip_sum_left]
    simp only [ip_sum_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun e _ => ?_
    rw [h.move]; simp
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.2.2.2, p.2.2.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.1, p.2.1, p.1,
        p.2.2.1, p.2.2.2.1), fun p => (p.2.2.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.1, p.2.2.1,
        p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩ :
        β × β × β × β × α × α × α × α ≃ α × α × α × α × β × β × β × β)
      (fun p => ip (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.1 p.1 (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v))
        (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.1 p.1 (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v)))
      (fun q => ip (d q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 (d q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 v))
        (d q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 (d q.1 q.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2 v)))
      (fun _ => rfl)
    simp only [Fintype.sum_prod_type] at h2
    exact h2
  · have h2 := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.1,
        p.2.2.2.2.2.2.2, p.1, p.2.1), fun p => (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.1, p.2.1,
        p.2.2.2.2.1, p.2.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩ :
        β × β × β × β × α × α × α × α ≃ α × α × β × β × α × α × β × β)
      (fun p => ip (d p.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v)
        ((if p.2.2.2.2.1 = p.2.2.2.2.2.2.1 then d p.2.2.2.2.2.1 p.2.2.2.2.2.2.2 p.2.1 p.2.1
            (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v) else 0)
          - (if p.2.2.2.2.2.2.2 = p.2.2.2.2.2.1 then d p.2.2.2.2.2.2.1 p.2.2.2.2.1 p.1 p.1
            (d p.2.2.2.2.2.2.2 p.2.2.2.2.2.2.1 p.2.2.1 p.2.2.2.1 v) else 0)))
      (fun q => ip (d q.2.1 q.1 q.2.2.1 q.2.2.2.1 v)
        ((if q.1 = q.2.2.2.2.1 then d q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2 q.2.2.2.2.2.2.2
            (d q.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.1 v) else 0)
          - (if q.2.2.2.2.2.1 = q.2.1 then d q.2.2.2.2.1 q.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.1
            (d q.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.1 q.2.2.2.1 v) else 0)))
      (fun _ => rfl)
    simp only [Fintype.sum_prod_type] at h2
    rw [h2]
    simp only [← ip_sum_right, h.sum_middle, ip_smul_right, ← Finset.mul_sum, ip_self]
    congr 1
    rw [Finset.sum_comm]
    exact h.sum_norm

omit [DecidableEq β] in
lemma ip_ite_ite (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] (x y : W) :
    ip (if p then if q then x else 0 else 0) (if r then if s then y else 0 else 0) =
      if p then if q then if r then if s then ip x y else 0 else 0 else 0 else 0 := by
  split_ifs <;> simp [ip_zero_left, ip_zero_right]

lemma sum_pp (h : UnitFamily d v L) : ∑ a, ∑ b, ∑ j, ∑ k, ip (d a b j k v) (d a b j k v) = L := by
  simp only [ip_self, h.sum_norm]

lemma sum_comm_one (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if b = c then if k = l then d a e j m v else 0 else 0)
      (if b = c then if k = l then d a e j m v else 0 else 0)) = Fintype.card α * Fintype.card β * L := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, h.sum_pp]
  ring

lemma sum_comm_two (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if e = a then if m = j then d c b l k v else 0 else 0)
      (if e = a then if m = j then d c b l k v else 0 else 0)) = Fintype.card α * Fintype.card β * L := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have h1 : ∑ b, ∑ c, ∑ _ : β, ∑ k, ∑ l, ip (d c b l k v) (d c b l k v) = Fintype.card β * L := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, ← h.sum_pp]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h1
  rw [h1]; ring

lemma sum_comm_cross (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if b = c then if k = l then d a e j m v else 0 else 0)
      (if e = a then if m = j then d c b l k v else 0 else 0)) = 0 := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [← ip_sum_right, h.right, ip_zero_right, Finset.sum_const_zero]

lemma sum_left_ip (h : UnitFamily d v L) (x : W) (j k : β) : ∑ a, ip x (d a a j k v) = 0 := by
  rw [← ip_sum_right, h.left, ip_zero_right]

lemma sum_right_ip (h : UnitFamily d v L) (x : W) (a b : α) : ∑ j, ip x (d a b j j v) = 0 := by
  rw [← ip_sum_right, h.right, ip_zero_right]

lemma sum_cross_one (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if b = c then if k = l then d a e j m v else 0 else 0)
      (if e = a then if k = l then d c b j m v else 0 else 0)) = 0 := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => h.sum_left_ip _ _ _

lemma sum_cross_two (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if b = c then if k = l then d a e j m v else 0 else 0)
      (if b = c then if m = j then d a e l k v else 0 else 0)) = 0 := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [h.sum_right_ip, Finset.sum_const_zero]

lemma sum_cross_three (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if e = a then if m = j then d c b l k v else 0 else 0)
      (if e = a then if k = l then d c b j m v else 0 else 0)) = 0 := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [← ip_sum_left, h.right, ip_zero_left, Finset.sum_const_zero]

lemma sum_cross_four (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ip (if e = a then if m = j then d c b l k v else 0 else 0)
      (if b = c then if m = j then d a e l k v else 0 else 0)) = 0 := by
  simp only [sum8, ip_ite_ite, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun m _ => h.sum_left_ip _ _ _

/-- The squared norm of the doubly antisymmetric part, in terms of `G`. -/
theorem sum_sq_quad (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2) =
      (L ^ 2 - ∑ j, ∑ k, ∑ l, ∑ m, ‖second d v j k l m‖ ^ 2) / 2
        + 3 / 4 * (Fintype.card α * Fintype.card β) * L := by
  let T := fun a b c e j k l m => d a b j k (d c e l m v)
  have e1 : ∀ a b c e j k l m, ‖quad d v a b c e j k l m‖ ^ 2 = 1 / 16 * (
      ip (T a b c e j k l m) (T a b c e j k l m) + ip (T c e a b j k l m) (T c e a b j k l m)
      + ip (T a b c e l m j k) (T a b c e l m j k) + ip (T c e a b l m j k) (T c e a b l m j k)
      - 2 * ip (T a b c e j k l m) (T c e a b j k l m) - 2 * ip (T a b c e j k l m) (T a b c e l m j k)
      + 2 * ip (T a b c e j k l m) (T c e a b l m j k) + 2 * ip (T c e a b j k l m) (T a b c e l m j k)
      - 2 * ip (T c e a b j k l m) (T c e a b l m j k) - 2 * ip (T a b c e l m j k) (T c e a b l m j k)) := by
    intro a b c e j k l m
    change ‖((1 / 4 : ℝ) : ℂ) • (T a b c e j k l m - T c e a b j k l m - T a b c e l m j k + T c e a b l m j k)‖ ^ 2 = _
    rw [← ip_self, ip_smul_left, ip_smul_right]
    generalize T a b c e j k l m = x1
    generalize T c e a b j k l m = x2
    generalize T a b c e l m j k = x3
    generalize T c e a b l m j k = x4
    simp only [ip_add_left, ip_sub_left, ip_add_right, ip_sub_right]
    rw [ip_comm x2 x1, ip_comm x3 x1, ip_comm x4 x1, ip_comm x3 x2, ip_comm x4 x2, ip_comm x4 x3]; ring
  have e2 : ∀ a b c e j k l m, ip (T a b c e j k l m) (T a b c e j k l m) + ip (T c e a b l m j k) (T c e a b l m j k)
      - 2 * ip (T a b c e j k l m) (T c e a b l m j k) =
      ip (if b = c then if k = l then d a e j m v else 0 else 0) (if b = c then if k = l then d a e j m v else 0 else 0)
      + ip (if e = a then if m = j then d c b l k v else 0 else 0)
          (if e = a then if m = j then d c b l k v else 0 else 0)
      - 2 * ip (if b = c then if k = l then d a e j m v else 0 else 0)
          (if e = a then if m = j then d c b l k v else 0 else 0) := by
    intro a b c e j k l m
    have h1 := congrArg (fun x => ip x x) (h.comm a b j k c e l m v)
    simp only [ip_sub_left, ip_sub_right] at h1
    rw [ip_comm (d c e l m (d a b j k v)) (d a b j k (d c e l m v)),
      ip_comm (if e = a then if m = j then d c b l k v else 0 else 0) (if b = c then _ else _)] at h1
    linarith
  have e3 : ∀ a b c e j k l m, ip (T a b c e j k l m) (T c e a b j k l m) - ip (T a b c e j k l m) (T a b c e l m j k)
      - ip (T c e a b j k l m) (T c e a b l m j k) + ip (T a b c e l m j k) (T c e a b l m j k) =
      ip (if b = c then if k = l then d a e j m v else 0 else 0) (if e = a then if k = l then d c b j m v else 0 else 0)
      - ip (if b = c then if k = l then d a e j m v else 0 else 0)
          (if b = c then if m = j then d a e l k v else 0 else 0)
      - ip (if e = a then if m = j then d c b l k v else 0 else 0)
          (if e = a then if k = l then d c b j m v else 0 else 0)
      + ip (if e = a then if m = j then d c b l k v else 0 else 0)
          (if b = c then if m = j then d a e l k v else 0 else 0) := by
    intro a b c e j k l m
    have h1 := congrArg₂ ip (h.comm a b j k c e l m v) (h.comm c e j k a b l m v)
    simp only [ip_sub_left, ip_sub_right] at h1
    rw [ip_comm (d c e l m (d a b j k v)) (d c e j k (d a b l m v)),
      ip_comm (d c e l m (d a b j k v)) (d a b l m (d c e j k v))] at h1
    linarith
  have s11 := h.sum_sq_prod
  have s22 := sum8_swap_left (fun a b c e j k l m => ip (T a b c e j k l m) (T a b c e j k l m))
  have s33 := sum8_swap_right (fun a b c e j k l m => ip (T a b c e j k l m) (T a b c e j k l m))
  have s44 := sum8_swap_right (fun a b c e j k l m => ip (T c e a b j k l m) (T c e a b j k l m))
  have s34 := sum8_swap_right (fun a b c e j k l m => ip (T a b c e j k l m) (T c e a b j k l m))
  have s24 := sum8_swap_left (fun a b c e j k l m => ip (T a b c e j k l m) (T a b c e l m j k))
  have s23 := sum8_swap_left (fun a b c e j k l m => ip (T a b c e j k l m) (T c e a b l m j k))
  have t2 : sum8 _ = sum8 _ := congrArg sum8 (funext fun a => funext fun b => funext fun c => funext fun e =>
    funext fun j => funext fun k => funext fun l => funext fun m => e2 a b c e j k l m)
  have t3 : sum8 _ = sum8 _ := congrArg sum8 (funext fun a => funext fun b => funext fun c => funext fun e =>
    funext fun j => funext fun k => funext fun l => funext fun m => e3 a b c e j k l m)
  simp only [sum8_add, sum8_sub, sum8_mul, h.sum_comm_one, h.sum_comm_two, h.sum_comm_cross] at t2
  simp only [sum8_add, sum8_sub, h.sum_cross_one, h.sum_cross_two, h.sum_cross_three, h.sum_cross_four] at t3
  rw [h.sum_sq_second]
  simp only [e1, sum8_add, sum8_sub, sum8_mul]
  change sum8 (fun a b c e j k l m => ip (T a b c e j k l m) (T a b c e j k l m)) = L ^ 2 at s11
  change _ = (L ^ 2 - (sum8 (fun a b c e j k l m => ip (T a b c e j k l m) (T c e a b j k l m)) + _)) / 2 + _
  linarith

/-- The trace of `quad` over the first matrix unit of the leg `α`. -/
theorem sum_quad_left (h : UnitFamily d v L) (c e j k l m) : ∑ a, quad d v a a c e j k l m =
    ((1 / 2 : ℝ) : ℂ) • ((if k = l then d c e j m v else 0) - (if m = j then d c e l k v else 0)) := by
  simp only [quad, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.trace_left, ← map_sum, h.left,
    map_zero]
  push_cast; module

/-- The trace of `quad` over the first matrix unit of the leg `β`. -/
theorem sum_quad_right (h : UnitFamily d v L) (a b c e l m) : ∑ j, quad d v a b c e j j l m =
    ((1 / 2 : ℝ) : ℂ) • ((if b = c then d a e l m v else 0) - (if e = a then d c b l m v else 0)) := by
  simp only [quad, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.trace_right, ← map_sum,
    h.right, map_zero]
  push_cast; module

lemma norm_half_sub (x y : W) : ‖((1 / 2 : ℝ) : ℂ) • (x - y)‖ ^ 2 = 1 / 4 * (ip x x + ip y y - 2 * ip x y) := by
  rw [← ip_self, ip_smul_left, ip_smul_right]
  simp only [ip_sub_left, ip_sub_right]
  rw [ip_comm y x]; ring

theorem sum_sq_quad_left (h : UnitFamily d v L) :
    ∑ c, ∑ e, ∑ j, ∑ k, ∑ l, ∑ m, ‖∑ a, quad d v a a c e j k l m‖ ^ 2 = Fintype.card β * L / 2 := by
  have h1 : ∑ c, ∑ e, ∑ j, ∑ k : β, ∑ l : β, ∑ m, (if k = l then ip (d c e j m v) (d c e j m v) else 0)
      = Fintype.card β * L := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, h.sum_pp]
  have h2 : ∑ c, ∑ e, ∑ j : β, ∑ k, ∑ l, ∑ m : β, (if m = j then ip (d c e l k v) (d c e l k v) else 0)
      = Fintype.card β * L := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← h.sum_pp]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h3 : ∑ c, ∑ e, ∑ j, ∑ k, ∑ l, ∑ m,
      (if k = l then if m = j then ip (d c e j m v) (d c e l k v) else 0 else 0) = 0 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h.sum_right_ip]
  have key : ∀ c e j k l m, ‖∑ a, quad d v a a c e j k l m‖ ^ 2 = 1 / 4 *
      ((if k = l then ip (d c e j m v) (d c e j m v) else 0) + (if m = j then ip (d c e l k v) (d c e l k v) else 0)
      - 2 * (if k = l then if m = j then ip (d c e j m v) (d c e l k v) else 0 else 0)) := by
    intro c e j k l m
    rw [h.sum_quad_left, norm_half_sub]
    split_ifs <;> simp [ip_zero_left, ip_zero_right]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3]
  ring

theorem sum_sq_quad_right (h : UnitFamily d v L) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ l, ∑ m, ‖∑ j, quad d v a b c e j j l m‖ ^ 2 = Fintype.card α * L / 2 := by
  have h1 : ∑ a, ∑ b : α, ∑ c : α, ∑ e, ∑ l, ∑ m, (if b = c then ip (d a e l m v) (d a e l m v) else 0)
      = Fintype.card α * L := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, h.sum_pp]
  have h2 : ∑ a : α, ∑ b, ∑ c, ∑ e : α, ∑ l, ∑ m, (if e = a then ip (d c b l m v) (d c b l m v) else 0)
      = Fintype.card α * L := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← h.sum_pp, Finset.sum_comm]
  have h3 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ l, ∑ m,
      (if b = c then if e = a then ip (d a e l m v) (d c b l m v) else 0 else 0) = 0 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun m _ => h.sum_left_ip _ _ _
  have key : ∀ a b c e l m, ‖∑ j, quad d v a b c e j j l m‖ ^ 2 = 1 / 4 *
      ((if b = c then ip (d a e l m v) (d a e l m v) else 0) + (if e = a then ip (d c b l m v) (d c b l m v) else 0)
      - 2 * (if b = c then if e = a then ip (d a e l m v) (d c b l m v) else 0 else 0)) := by
    intro a b c e l m
    rw [h.sum_quad_right, norm_half_sub]
    split_ifs <;> simp [ip_zero_left, ip_zero_right]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3]
  ring

end UnitFamily

end PathGap

end
