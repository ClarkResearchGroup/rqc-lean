import PathGap.Sector.QuarticTotal

/-!
# Two inequalities for the doubly antisymmetric part

Let `u = ∑ ‖quad‖² − (n / a + a / n) L`. This is the squared norm of `quad` with all matrix units replaced by their
traceless parts.

* `UnitFamily.quad_ge`: `(n / a + a / n) L ≤ ∑ ‖quad‖²`;
* `UnitFamily.sum_contract_quad_le`: the contraction `∑ⱼ quad a b c e k j j m` has squared norm at most
  `(n / 2) u + (n² / (2 a)) L`.
-/

noncomputable section

namespace PathGap

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

lemma slPart_neg {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → κ → κ → κ → W) (a b c e : κ) :
    slPart (fun a b c e => - f a b c e) a b c e = - slPart f a b c e := by
  simp only [slPart, Finset.sum_neg_distrib, smul_neg]
  split_ifs <;> abel

lemma slPart_sum {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] (f : τ → κ → κ → κ → κ → W) (a b c e : κ) :
    slPart (fun a b c e => ∑ t, f t a b c e) a b c e = ∑ t, slPart (f t) a b c e := by
  simp only [slPart, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    split_ifs
    · rw [← Finset.smul_sum, Finset.sum_comm]
    · simp
  · split_ifs
    · rw [← Finset.smul_sum, Finset.sum_comm]
    · simp

lemma slPart_contract {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ → κ → κ → κ → W) (k m : κ) :
    ∑ j, slPart f k j j m = ∑ j, f k j j m := by
  simp [slPart, Finset.sum_add_distrib, Finset.sum_sub_distrib]

omit [DecidableEq α] [DecidableEq β] in
lemma sum8_comm (f : α → α → α → α → β → β → β → β → ℝ) :
    sum8 f = ∑ j, ∑ k, ∑ l, ∑ m, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e j k l m := by
  unfold sum8
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × α × α × α))) (t := (Finset.univ : Finset (β × β × β × β)))
    (f := fun p q => f p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2.1 q.2.2.1 q.2.2.2)
  simpa only [Fintype.sum_prod_type] using h

omit [DecidableEq α] [DecidableEq β] in
lemma sum_comm_two_four (f : α → α → α → α → β → β → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, f a b c e k m = ∑ k, ∑ m, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e k m := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (α × α × α × α))) (t := (Finset.univ : Finset (β × β)))
    (f := fun p q => f p.1 p.2.1 p.2.2.1 p.2.2.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

omit [DecidableEq α] [DecidableEq β] in
lemma sum_comm_two_two (f : α → α → β → β → ℝ) :
    ∑ k, ∑ m, ∑ c, ∑ e, f c e k m = ∑ c, ∑ e, ∑ k, ∑ m, f c e k m := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (β × β))) (t := (Finset.univ : Finset (α × α)))
    (f := fun q p => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

omit [DecidableEq α] [DecidableEq β] in
lemma sum_comm_four_two (f : α → α → β → β → β → β → ℝ) :
    ∑ j, ∑ k, ∑ l, ∑ m, ∑ c, ∑ e, f c e j k l m = ∑ c, ∑ e, ∑ j, ∑ k, ∑ l, ∑ m, f c e j k l m := by
  have h := Finset.sum_comm (s := (Finset.univ : Finset (β × β × β × β))) (t := (Finset.univ : Finset (α × α)))
    (f := fun q p => f p.1 p.2 q.1 q.2.1 q.2.2.1 q.2.2.2)
  simpa only [Fintype.sum_prod_type] using h

variable {d : α → α → β → β → W →ₗ[ℂ] W} {v : W} {L : ℝ}

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma quad_antisymm_left (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) :
    quad d v a b c e j k l m = - quad d v c e a b j k l m := by
  simp only [quad]; module

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma quad_antisymm_right (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) :
    quad d v a b c e j k l m = - quad d v a b c e l m j k := by
  simp only [quad]; module

/-- The part of `quad` that is traceless in the leg `α`. -/
def quadA (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) : W :=
  slPart (fun a b c e => quad d v a b c e j k l m) a b c e

omit [Fintype β] [DecidableEq β] in
lemma quadA_antisymm (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) :
    quadA d v a b c e j k l m = - quadA d v a b c e l m j k := by
  rw [quadA, quadA, ← slPart_neg]
  congr 1
  funext a b c e
  exact quad_antisymm_right d v a b c e j k l m

/-- The part of `quad` that is traceless in both legs. -/
def quadB (d : α → α → β → β → W →ₗ[ℂ] W) (v : W) (a b c e : α) (j k l m : β) : W :=
  slPart (quadA d v a b c e) j k l m

namespace UnitFamily

theorem sum_quadA [Nonempty α] (h : UnitFamily d v L) : sum8 (fun a b c e j k l m => ‖quadA d v a b c e j k l m‖ ^ 2) =
    sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2) - Fintype.card β / Fintype.card α * L := by
  rw [sum8_comm, sum8_comm]
  have h1 : ∀ j k l m, ∑ a, ∑ b, ∑ c, ∑ e, ‖quadA d v a b c e j k l m‖ ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ e, ‖quad d v a b c e j k l m‖ ^ 2
        - 2 / (Fintype.card α : ℝ) * ∑ c, ∑ e, ‖∑ a, quad d v a a c e j k l m‖ ^ 2 := fun j k l m =>
    sum_slPart (f := fun a b c e => quad d v a b c e j k l m) fun a b c e => quad_antisymm_left d v a b c e j k l m
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_comm_four_two (fun c e j k l m => ‖∑ a, quad d v a a c e j k l m‖ ^ 2), h.sum_sq_quad_left]
  ring

lemma sum_quadA_right (h : UnitFamily d v L) (a b c e l m) :
    ∑ j, quadA d v a b c e j j l m = ∑ j, quad d v a b c e j j l m := by
  have h0 : ∀ c e, ∑ i, ∑ j, quad d v i i c e j j l m = 0 := by
    intro c e
    rw [Finset.sum_comm]
    simp only [h.sum_quad_left, ← Finset.smul_sum, Finset.sum_sub_distrib]
    simp
  simp only [quadA]
  rw [← slPart_sum (fun j a b c e => quad d v a b c e j j l m)]
  simp [slPart, h0]

theorem sum_quadB [Nonempty α] [Nonempty β] (h : UnitFamily d v L) :
    sum8 (fun a b c e j k l m => ‖quadB d v a b c e j k l m‖ ^ 2) =
      sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2)
        - ((Fintype.card β : ℝ) / Fintype.card α + (Fintype.card α : ℝ) / Fintype.card β) * L := by
  have h1 : ∀ a b c e, ∑ j, ∑ k, ∑ l, ∑ m, ‖quadB d v a b c e j k l m‖ ^ 2 =
      ∑ j, ∑ k, ∑ l, ∑ m, ‖quadA d v a b c e j k l m‖ ^ 2
        - 2 / (Fintype.card β : ℝ) * ∑ l, ∑ m, ‖∑ j, quadA d v a b c e j j l m‖ ^ 2 := fun a b c e =>
    sum_slPart (f := quadA d v a b c e) fun j k l m => quadA_antisymm d v a b c e j k l m
  have h2 := h.sum_quadA
  simp only [sum8] at h2 ⊢
  simp only [h1, h.sum_quadA_right, Finset.sum_sub_distrib, ← Finset.mul_sum, h.sum_sq_quad_right, h2]
  ring

/-- A lower bound on the squared norm of the doubly antisymmetric part. -/
theorem quad_ge [Nonempty α] [Nonempty β] (h : UnitFamily d v L) :
    ((Fintype.card β : ℝ) / Fintype.card α + (Fintype.card α : ℝ) / Fintype.card β) * L ≤
      sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2) := by
  have h0 : 0 ≤ sum8 (fun a b c e j k l m => ‖quadB d v a b c e j k l m‖ ^ 2) := by
    unfold sum8
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg
      fun e _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun m _ => sq_nonneg _
  rw [h.sum_quadB] at h0
  linarith

lemma sum_contract_left (h : UnitFamily d v L) (c e k m) :
    ∑ a, ∑ j, quad d v a a c e k j j m = ((Fintype.card β / 2 : ℝ) : ℂ) • d c e k m v := by
  rw [Finset.sum_comm]
  simp only [h.sum_quad_left, ← Finset.smul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ j, (if m = k then d c e j j v else 0) = 0 := by
    split_ifs
    · exact h.right c e
    · simp
  rw [h1]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, sub_zero, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast; ring

/-- An upper bound on the squared norm of the contraction of the doubly antisymmetric part. -/
theorem sum_contract_quad_le [Nonempty α] [Nonempty β] (h : UnitFamily d v L) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ‖∑ j, quad d v a b c e k j j m‖ ^ 2 ≤
      (Fintype.card β : ℝ) / 2 * (sum8 (fun a b c e j k l m => ‖quad d v a b c e j k l m‖ ^ 2)
        - ((Fintype.card β : ℝ) / Fintype.card α + (Fintype.card α : ℝ) / Fintype.card β) * L)
        + (Fintype.card β : ℝ) ^ 2 / (2 * Fintype.card α) * L := by
  have hA : ∀ a b c e k m, ∑ j, quadB d v a b c e k j j m
      = slPart (fun a b c e => ∑ j, quad d v a b c e k j j m) a b c e := by
    intro a b c e k m
    simp only [quadB]
    rw [slPart_contract, slPart_sum (fun j a b c e => quad d v a b c e k j j m)]
    rfl
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ‖∑ j, quadB d v a b c e k j j m‖ ^ 2 ≤
      (Fintype.card β : ℝ) / 2 * sum8 (fun a b c e j k l m => ‖quadB d v a b c e j k l m‖ ^ 2) := by
    calc _ ≤ ∑ a, ∑ b, ∑ c, ∑ e, (Fintype.card β : ℝ) / 2 * ∑ j, ∑ k, ∑ l, ∑ m, ‖quadB d v a b c e j k l m‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
            Finset.sum_le_sum fun e _ =>
              sum_contract_le fun j k l m => slPart_antisymm (quadA_antisymm d v a b c e) j k l m
      _ = _ := by simp only [sum8, ← Finset.mul_sum]
  have h2 : ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ‖∑ j, quadB d v a b c e k j j m‖ ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ e, ∑ k, ∑ m, ‖∑ j, quad d v a b c e k j j m‖ ^ 2
        - (Fintype.card β : ℝ) ^ 2 / (2 * Fintype.card α) * L := by
    rw [sum_comm_two_four (fun a b c e k m => ‖∑ j, quadB d v a b c e k j j m‖ ^ 2),
      sum_comm_two_four (fun a b c e k m => ‖∑ j, quad d v a b c e k j j m‖ ^ 2)]
    have h3 : ∀ k m, ∑ a, ∑ b, ∑ c, ∑ e, ‖∑ j, quadB d v a b c e k j j m‖ ^ 2 =
        ∑ a, ∑ b, ∑ c, ∑ e, ‖∑ j, quad d v a b c e k j j m‖ ^ 2
          - 2 / (Fintype.card α : ℝ) * ∑ c, ∑ e, ‖∑ a, ∑ j, quad d v a a c e k j j m‖ ^ 2 := by
      intro k m
      simp only [hA]
      refine sum_slPart fun a b c e => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => quad_antisymm_left d v a b c e k j j m
    have h4 : ∀ c e k m, ‖∑ a, ∑ j, quad d v a a c e k j j m‖ ^ 2
        = ((Fintype.card β : ℝ) / 2) ^ 2 * ‖d c e k m v‖ ^ 2 := by
      intro c e k m
      rw [h.sum_contract_left, ← ip_self, ip_smul_left, ip_smul_right, ip_self]; ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_comm_two_two (fun c e k m => ‖∑ a, ∑ j, quad d v a a c e k j j m‖ ^ 2)]
    simp only [h4, ← Finset.mul_sum, h.sum_norm]
    ring
  rw [h2, h.sum_quadB] at h1
  linarith

end UnitFamily

end PathGap

end
