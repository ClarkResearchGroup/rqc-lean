import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite products in a normed ring

Products `finProd f = f 0 * f 1 * ⋯ * f (n - 1)` of elements of a ring that need not be commutative.

## Main results

* `finProd_mul`, `finProd_comm`: products of products, if the factors at different places commute;
* `finProd_sum`: the product of `n` sums over `Fin j` is the sum over all `w : Fin n → Fin j` of the products;
* `norm_finProd_le`, `norm_finProd_sub_le`: norms of products and of differences of products;
* `norm_list_prod_sub_le`: the difference of two products of contractions is at most the sum of the differences;
* `one_add_pow_sub_one_le`: `(1 + x)^n - 1 ≤ 2 n x` for `n x ≤ 1`.
-/

noncomputable section

namespace StrongKDesign.GridDecay

/-! ## Products over `Fin n` -/

section Monoid

variable {R : Type*} [Monoid R]

/-- The product `f 0 * f 1 * ⋯ * f (n - 1)`. -/
def finProd {n : ℕ} (f : Fin n → R) : R := (List.ofFn f).prod

theorem finProd_zero (f : Fin 0 → R) : finProd f = 1 := by
  rw [finProd, List.ofFn_zero, List.prod_nil]

theorem finProd_succ {n : ℕ} (f : Fin (n + 1) → R) : finProd f = f 0 * finProd fun i => f i.succ := by
  rw [finProd, List.ofFn_succ, List.prod_cons, finProd]

theorem commute_finProd {n : ℕ} {x : R} {f : Fin n → R} (h : ∀ i, Commute x (f i)) : Commute x (finProd f) := by
  induction n with
  | zero =>
    rw [finProd_zero]
    exact Commute.one_right x
  | succ n ih =>
    rw [finProd_succ]
    exact (h 0).mul_right (ih fun i => h i.succ)

/-- The product of the products `f i * g i`, if `g i` commutes with `f k` for `i ≠ k`. -/
theorem finProd_mul {n : ℕ} {f g : Fin n → R} (h : ∀ i k, i ≠ k → Commute (g i) (f k)) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => rw [finProd_zero, finProd_zero, finProd_zero, one_mul]
  | succ n ih =>
    have h0 : Commute (g 0) (finProd fun i => f i.succ) := commute_finProd fun i => h 0 i.succ (Fin.succ_ne_zero i).symm
    rw [finProd_succ, finProd_succ f, finProd_succ g,
      @ih (fun i => f i.succ) (fun i => g i.succ) fun i k hik => h i.succ k.succ fun h' => hik (Fin.succ_injective n h')]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, h0.eq]

/-- The two orders of a double product agree if the factors at places in different rows and columns commute. -/
theorem finProd_comm {m n : ℕ} {x : Fin m → Fin n → R}
    (h : ∀ a a' b b', a ≠ a' → b ≠ b' → Commute (x a b) (x a' b')) :
    finProd (fun a => finProd fun b => x a b) = finProd fun b => finProd fun a => x a b := by
  induction m with
  | zero =>
    have h1 : ∀ k : ℕ, finProd (fun _ : Fin k => (1 : R)) = 1 := fun k => by
      induction k with
      | zero => rw [finProd_zero]
      | succ k ih => rw [finProd_succ, ih, one_mul]
    simp only [finProd_zero, h1]
  | succ m ih =>
    rw [finProd_succ, @ih (fun a b => x a.succ b) fun a a' b b' ha hb =>
      h a.succ a'.succ b b' (fun h' => ha (Fin.succ_injective m h')) hb]
    simp only [finProd_succ (n := m)]
    exact (finProd_mul (f := fun b => x 0 b) (g := fun b => finProd fun a => x a.succ b) fun b b' hb =>
      (commute_finProd fun a => h 0 a.succ b' b (Fin.succ_ne_zero a).symm hb.symm).symm).symm

end Monoid

/-- **Expansion of a product of sums.** -/
theorem finProd_sum {R : Type*} [Ring R] {n j : ℕ} (f : Fin n → Fin j → R) :
    finProd (fun b => ∑ s, f b s) = ∑ w : Fin n → Fin j, finProd fun b => f b (w b) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique, finProd_zero, finProd_zero]
  | succ n ih =>
    rw [finProd_succ, ih, Finset.sum_mul_sum, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Fin j),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => ?_
    rw [finProd_succ]
    rfl

/-! ## Norms -/

section Norm

variable {R : Type*} [NormedRing R]

theorem norm_finProd_le (h1 : ‖(1 : R)‖ ≤ 1) {n : ℕ} {f : Fin n → R} {c : Fin n → ℝ} (h : ∀ i, ‖f i‖ ≤ c i) :
    ‖finProd f‖ ≤ ∏ i, c i := by
  induction n with
  | zero => rwa [finProd_zero, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    rw [finProd_succ, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h 0) (ih fun i => h i.succ) (norm_nonneg _) ((norm_nonneg _).trans (h 0)))

theorem norm_finProd_le_one (h1 : ‖(1 : R)‖ ≤ 1) {n : ℕ} {f : Fin n → R} (h : ∀ i, ‖f i‖ ≤ 1) : ‖finProd f‖ ≤ 1 :=
  (norm_finProd_le h1 h).trans_eq (Finset.prod_const_one)

/-- If `‖f i - g i‖ ≤ e` and `‖g i‖ ≤ 1` for all `i`, then the products differ by at most `(1 + e)^n - 1`. -/
theorem norm_finProd_sub_le (h1 : ‖(1 : R)‖ ≤ 1) {e : ℝ} (he : 0 ≤ e) {n : ℕ} {f g : Fin n → R}
    (hg : ∀ i, ‖g i‖ ≤ 1) (hfg : ∀ i, ‖f i - g i‖ ≤ e) : ‖finProd f - finProd g‖ ≤ (1 + e) ^ n - 1 := by
  induction n with
  | zero => rw [finProd_zero, finProd_zero, sub_self, norm_zero, pow_zero, sub_self]
  | succ n ih =>
    have hf : ∀ i, ‖f i‖ ≤ 1 + e := fun i => by
      have h2 := norm_add_le (g i) (f i - g i)
      rw [add_sub_cancel] at h2
      linarith only [h2, hg i, hfg i]
    have h3 : ‖finProd fun i : Fin n => f i.succ‖ ≤ (1 + e) ^ n := by
      refine (norm_finProd_le h1 fun i : Fin n => hf i.succ).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 := ih (fun i => hg i.succ) fun i => hfg i.succ
    have e1 : finProd f - finProd g = (f 0 - g 0) * finProd (fun i => f i.succ) +
        g 0 * (finProd (fun i => f i.succ) - finProd fun i => g i.succ) := by
      rw [finProd_succ, finProd_succ g, sub_mul, mul_sub]
      abel
    rw [e1]
    calc _ ≤ e * (1 + e) ^ n + 1 * ((1 + e) ^ n - 1) :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul (hfg 0) h3 (norm_nonneg _) he))
            ((norm_mul_le _ _).trans (mul_le_mul (hg 0) h4 (norm_nonneg _) zero_le_one)))
      _ = (1 + e) ^ (n + 1) - 1 := by ring

/-- **Products over a list.** Let `U i`, `V i`, `W i` be contractions such that `V i` commutes with `U k` for different
members `i`, `k` of a list without repetitions. If `‖U i V i - W i‖ ≤ η`, then `(∏ U i) (∏ V i)` is within `|l| η` of
`∏ W i`. -/
theorem norm_list_prod_sub_le (h1 : ‖(1 : R)‖ ≤ 1) {κ : Type*} {U V W : κ → R} {η : ℝ} {l : List κ}
    (hl : l.Nodup) (hU : ∀ i ∈ l, ‖U i‖ ≤ 1) (hV : ∀ i ∈ l, ‖V i‖ ≤ 1) (hW : ∀ i ∈ l, ‖W i‖ ≤ 1)
    (hcomm : ∀ i ∈ l, ∀ k ∈ l, i ≠ k → Commute (V i) (U k)) (h : ∀ i ∈ l, ‖U i * V i - W i‖ ≤ η) :
    ‖(l.map U).prod * (l.map V).prod - (l.map W).prod‖ ≤ l.length * η := by
  have hprod : ∀ {F : κ → R} {l : List κ}, (∀ i ∈ l, ‖F i‖ ≤ 1) → ‖(l.map F).prod‖ ≤ 1 := by
    intro F l
    induction l with
    | nil => exact fun _ => by rwa [List.map_nil, List.prod_nil]
    | cons i l ih =>
      intro hF
      rw [List.map_cons, List.prod_cons]
      exact (norm_mul_le _ _).trans ((mul_le_mul (hF i List.mem_cons_self)
        (ih fun k hk => hF k (List.mem_cons_of_mem i hk)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, sub_self, norm_zero, List.length_nil, Nat.cast_zero, zero_mul,
      le_refl]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have hmem : ∀ k ∈ l, k ∈ i :: l := fun k hk => List.mem_cons_of_mem i hk
    have ih' := ih hl' (fun k hk => hU k (hmem k hk)) (fun k hk => hV k (hmem k hk)) (fun k hk => hW k (hmem k hk))
      (fun k hk m hm => hcomm k (hmem k hk) m (hmem m hm)) fun k hk => h k (hmem k hk)
    have hc : Commute (V i) (l.map U).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      exact hcomm i List.mem_cons_self k (hmem k hk) fun h' => hi (h' ▸ hk)
    have hUV : ‖(l.map U).prod * (l.map V).prod‖ ≤ 1 := (norm_mul_le _ _).trans
      ((mul_le_mul (hprod fun k hk => hU k (hmem k hk)) (hprod fun k hk => hV k (hmem k hk)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1))
    have hWi := hW i List.mem_cons_self
    have hη := h i List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    generalize (l.map U).prod = P at *
    generalize (l.map V).prod = Q at *
    generalize (l.map W).prod = S at *
    have e1 : U i * P * (V i * Q) - W i * S = (U i * V i - W i) * (P * Q) + W i * (P * Q - S) := by
      have e2 : U i * P * (V i * Q) = U i * V i * (P * Q) := by
        calc U i * P * (V i * Q) = U i * (P * V i) * Q := by simp only [mul_assoc]
          _ = U i * (V i * P) * Q := by rw [hc.eq]
          _ = U i * V i * (P * Q) := by simp only [mul_assoc]
      rw [e2, sub_mul, mul_sub]
      abel
    rw [e1]
    have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
    calc _ ≤ η * 1 + 1 * (l.length * η) :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul hη hUV (norm_nonneg _) hη0))
            ((norm_mul_le _ _).trans (mul_le_mul hWi ih' (norm_nonneg _) zero_le_one)))
      _ = (l.length + 1) * η := by ring

end Norm

/-- `(1 + x)^n - 1 ≤ 2 n x` if `0 ≤ x` and `n x ≤ 1`. -/
theorem one_add_pow_sub_one_le {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hn : n * x ≤ 1) : (1 + x) ^ n - 1 ≤ 2 * (n * x) := by
  have h0 : 0 ≤ n * x := mul_nonneg (Nat.cast_nonneg n) hx
  have h1 : (1 + x) ^ n ≤ Real.exp (n * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [Real.add_one_le_exp x]) n
  have h2 := Real.abs_exp_sub_one_le (x := n * x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h2
  linarith only [h1, (abs_le.1 h2).2]

end StrongKDesign.GridDecay

end
