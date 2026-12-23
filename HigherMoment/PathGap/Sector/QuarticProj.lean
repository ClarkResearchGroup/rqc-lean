import PathGap.Sector.QuarticUnits

/-!
# Antisymmetric families of vectors with two matrix indices

For a family `f a b c e` of vectors, indexed by two matrix units `e_{ab}`, `e_{ce}` and antisymmetric under their
exchange:

* `slPart f`: the family with both matrix units replaced by their traceless parts;
* `sum_slPart`: `∑ ‖slPart f‖² = ∑ ‖f‖² − (2 / N) ∑ ‖∑ₐ f a a c e‖²`;
* `sum_contract_le`: `∑ ‖∑ⱼ f k j j m‖² ≤ (N / 2) ∑ ‖f‖²`.
-/

noncomputable section

namespace PathGap

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The family `f` with both matrix units replaced by their traceless parts, for antisymmetric `f`. -/
def slPart (f : κ → κ → κ → κ → W) (a b c e : κ) : W :=
  f a b c e - (if a = b then (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, f i i c e else 0)
    + (if c = e then (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i, f i i a b else 0)

lemma slPart_antisymm {f : κ → κ → κ → κ → W} (hf : ∀ a b c e, f a b c e = - f c e a b) (a b c e : κ) :
    slPart f a b c e = - slPart f c e a b := by
  unfold slPart; rw [hf a b c e]; abel

lemma norm_sq_three (x y z : W) :
    ‖x - y + z‖ ^ 2 = ip x x + ip y y + ip z z - 2 * ip x y + 2 * ip x z - 2 * ip y z := by
  rw [← ip_self]
  simp only [ip_add_left, ip_sub_left, ip_add_right, ip_sub_right]
  rw [ip_comm y x, ip_comm z x, ip_comm z y]; ring

lemma ip_ite_right (p : Prop) [Decidable p] (x y : W) : ip x (if p then y else 0) = if p then ip x y else 0 := by
  split_ifs <;> simp [ip_zero_right]

lemma ip_ite_left (p : Prop) [Decidable p] (x y : W) : ip (if p then x else 0) y = if p then ip x y else 0 := by
  split_ifs <;> simp [ip_zero_left]

omit [DecidableEq κ] in
lemma sum_diag_diag {f : κ → κ → κ → κ → W} (hf : ∀ a b c e, f a b c e = - f c e a b) :
    ∑ c, ∑ i, f i i c c = 0 := by
  have h : ∑ c, ∑ i, f i i c c = - ∑ c, ∑ i, f i i c c := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hf _ _ _ _
  have h2 : (2 : ℂ) • ∑ c, ∑ i, f i i c c = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp
  simpa using h2

/-- The norm of the traceless part of an antisymmetric family. -/
theorem sum_slPart [Nonempty κ] {f : κ → κ → κ → κ → W} (hf : ∀ a b c e, f a b c e = - f c e a b) :
    ∑ a, ∑ b, ∑ c, ∑ e, ‖slPart f a b c e‖ ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ e, ‖f a b c e‖ ^ 2 - 2 / (Fintype.card κ : ℝ) * ∑ c, ∑ e, ‖∑ i, f i i c e‖ ^ 2 := by
  have hN : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set r : ℝ := (Fintype.card κ : ℝ)⁻¹ with hr
  set g : κ → κ → W := fun c e => ∑ i, f i i c e with hg
  have hg' : ∀ a b, ∑ c, f a b c c = - g a b := by
    intro a b
    simp only [hg, hf a b, Finset.sum_neg_distrib]
  have hgg : ∑ c, g c c = 0 := sum_diag_diag hf
  have h1 : ∑ a : κ, ∑ b : κ, ∑ c, ∑ e, (if a = b then r * (r * ip (g c e) (g c e)) else 0)
      = r * ∑ c, ∑ e, ip (g c e) (g c e) := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hr]; field_simp
  have h2 : ∑ a, ∑ b, ∑ c : κ, ∑ e : κ, (if c = e then r * (r * ip (g a b) (g a b)) else 0)
      = r * ∑ c, ∑ e, ip (g c e) (g c e) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hr]; field_simp
  have h3 : ∑ a, ∑ b, ∑ c, ∑ e, (if a = b then r * ip (f a b c e) (g c e) else 0)
      = r * ∑ c, ∑ e, ip (g c e) (g c e) := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ip_sum_left]
  have h4 : ∑ a, ∑ b, ∑ c, ∑ e, (if c = e then r * ip (f a b c e) (g a b) else 0)
      = - (r * ∑ c, ∑ e, ip (g c e) (g c e)) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← ip_sum_left, hg']
    simp [ip, Finset.sum_neg_distrib]
  have h5 : ∑ a, ∑ b, ∑ c, ∑ e, (if a = b then if c = e then r * (r * ip (g c e) (g a b)) else 0 else 0) = 0 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← ip_sum_left, hgg, ip_zero_left, mul_zero]
  have key : ∀ a b c e, ‖slPart f a b c e‖ ^ 2 = ip (f a b c e) (f a b c e)
      + (if a = b then r * (r * ip (g c e) (g c e)) else 0) + (if c = e then r * (r * ip (g a b) (g a b)) else 0)
      - 2 * (if a = b then r * ip (f a b c e) (g c e) else 0) + 2 * (if c = e then r * ip (f a b c e) (g a b) else 0)
      - 2 * (if a = b then if c = e then r * (r * ip (g c e) (g a b)) else 0 else 0) := by
    intro a b c e
    rw [slPart, norm_sq_three]
    simp only [ip_ite_left, ip_ite_right, ip_smul_left, ip_smul_right]
    split_ifs <;> simp [hg, hr]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, h4, h5, ← ip_self]
  rw [hr]; ring

/-- The square `∑ ‖f − (contraction terms)‖²` for an antisymmetric family with contraction `M`. -/
lemma sum_contract_expand [Nonempty κ] {f : κ → κ → κ → κ → W} {M : κ → κ → W} (hM : ∀ k m, ∑ j, f k j j m = M k m)
    (hM' : ∀ l k, ∑ j, f j k l j = - M l k) {r S : ℝ} (hr : r = (Fintype.card κ : ℝ)⁻¹)
    (hS : S = ∑ k, ∑ m, ip (M k m) (M k m)) :
    ∑ j, ∑ k, ∑ l, ∑ m,
      ‖f j k l m - (if k = l then (r : ℂ) • M j m else 0) + (if m = j then (r : ℂ) • M l k else 0)‖ ^ 2
      = ∑ a, ∑ b, ∑ c, ∑ e, ip (f a b c e) (f a b c e) - 2 * (r * S)
        - 2 * (r * (r * ip (∑ k, M k k) (∑ k, M k k))) := by
  have hN : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∑ j, ∑ k : κ, ∑ l : κ, ∑ m, (if k = l then r * (r * ip (M j m) (M j m)) else 0) = r * S := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hr, hS]; field_simp
  have h2 : ∑ j : κ, ∑ k, ∑ l, ∑ m : κ, (if m = j then r * (r * ip (M l k) (M l k)) else 0) = r * S := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [hr, hS, Finset.sum_comm]; field_simp
  have h3 : ∑ j, ∑ k, ∑ l, ∑ m, (if k = l then r * ip (f j k l m) (M j m) else 0) = r * S := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    rw [hS]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ip_sum_left, hM]
  have h4 : ∑ j, ∑ k, ∑ l, ∑ m, (if m = j then r * ip (f j k l m) (M l k) else 0) = - (r * S) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [← mul_neg]
    congr 1
    rw [Finset.sum_comm, hS]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ip_sum_left, hM']
    simp [ip]
  have h5 : ∑ j, ∑ k, ∑ l, ∑ m, (if k = l then if m = j then r * (r * ip (M j m) (M l k)) else 0 else 0)
      = r * (r * ip (∑ k, M k k) (∑ k, M k k)) := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ← Finset.mul_sum, ← ip_sum_right, ← ip_sum_left]
  have key : ∀ j k l m, ‖f j k l m - (if k = l then (r : ℂ) • M j m else 0) + (if m = j then (r : ℂ) • M l k else 0)‖
      ^ 2
      = ip (f j k l m) (f j k l m)
      + (if k = l then r * (r * ip (M j m) (M j m)) else 0) + (if m = j then r * (r * ip (M l k) (M l k)) else 0)
      - 2 * (if k = l then r * ip (f j k l m) (M j m) else 0) + 2 * (if m = j then r * ip (f j k l m) (M l k) else 0)
      - 2 * (if k = l then if m = j then r * (r * ip (M j m) (M l k)) else 0 else 0) := by
    intro j k l m
    rw [norm_sq_three]
    simp only [ip_ite_left, ip_ite_right, ip_smul_left, ip_smul_right]
    split_ifs <;> simp
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, h4, h5]
  ring

/-- The contraction of an antisymmetric family. -/
theorem sum_contract_le [Nonempty κ] {f : κ → κ → κ → κ → W} (hf : ∀ a b c e, f a b c e = - f c e a b) :
    ∑ k, ∑ m, ‖∑ j, f k j j m‖ ^ 2 ≤ (Fintype.card κ : ℝ) / 2 * ∑ a, ∑ b, ∑ c, ∑ e, ‖f a b c e‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hM' : ∀ l k, ∑ j, f j k l j = - ∑ j, f l j j k := by
    intro a b
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hf i b a i
  have h := sum_contract_expand (M := fun k m => ∑ j, f k j j m) (fun _ _ => rfl) hM' rfl rfl
  have hpos := h.symm.trans_ge (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    Finset.sum_nonneg fun m _ => sq_nonneg _)
  simp only [ip_self] at hpos
  set S := ∑ k, ∑ m, ‖∑ j, f k j j m‖ ^ 2
  set F := ∑ a, ∑ b, ∑ c, ∑ e, ‖f a b c e‖ ^ 2
  have hr0 : 0 < (Fintype.card κ : ℝ)⁻¹ := inv_pos.2 hN
  have hle : 2 * ((Fintype.card κ : ℝ)⁻¹ * S) ≤ F := by
    have := mul_nonneg hr0.le (mul_nonneg hr0.le (sq_nonneg ‖∑ k, ∑ j, f k j j k‖))
    linarith
  calc S = (Fintype.card κ : ℝ) / 2 * (2 * ((Fintype.card κ : ℝ)⁻¹ * S)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

end PathGap

end
