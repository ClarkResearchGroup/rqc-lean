import Misc.Designs.Sharpenings.GridWeakAdditive.LineAlong
import Misc.Designs.Sharpenings.GridWeakAdditive.Rows

/-!
# The block along the side

`B` is a nonempty set in the plane whose rows meet at most `m` pairs of the second layer. The columns of `B` are
independent in the two layers along the side, so the weight of the nonempty outcomes is `∏ t - ∏ z` over the columns,
`t` the total weight and `z` the weight of the empty set.

* `free_two_le`, `free_two_twin_le`: qubits. The second bound holds if two columns of `B` are equal and nonempty.
* `free_large_le`: `q ≥ 3`, one bound for all sets.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run ne hop)

/-! ## Columns -/

/-- The weight of the nonempty outcomes is the product of the total weights of the columns minus the product of the
weights of the empty set. -/
private theorem run_free_eq (c : ℝ) (p : Fin 2) (B : Finset (ℤ × ℤ)) :
    run c (freeBlock p) ne B =
      (∏ x ∈ B.image Prod.fst, tot c (freeL p) (col B x)) - ∏ x ∈ B.image Prod.fst, emp c (freeL p) (col B x) := by
  have e : freeBlock p = (freeL p).map fun g (z : ℤ × ℤ) => (z.1, g z.2) := rfl
  have h1 : run c (freeBlock p) (fun _ => 1) B = ∏ x ∈ B.image Prod.fst, tot c (freeL p) (col B x) := by
    have h := run_cols c (freeL p) (fun _ => 1) rfl B
    simp only [prod_const_one] at h
    rw [e]
    exact h
  have h0 : run c (freeBlock p) (fun C => ∏ x ∈ C.image Prod.fst, (if col C x = ∅ then (1 : ℝ) else 0)) B =
      ∏ x ∈ B.image Prod.fst, emp c (freeL p) (col B x) := by
    rw [e]
    exact run_cols c (freeL p) (fun s => if s = ∅ then 1 else 0) (ite_eq_left rfl) B
  have hsum : (fun C : Finset (ℤ × ℤ) => ne C + ∏ x ∈ C.image Prod.fst, (if col C x = ∅ then (1 : ℝ) else 0)) =
      fun _ => 1 := by
    funext C
    by_cases hC : C = ∅
    · subst hC
      simp [TorusWeak.ne]
    · obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hC
      have hz' : col C z.1 ≠ ∅ := ne_empty_of_mem (mem_col.2 (show (z.1, z.2) ∈ C from hz))
      rw [prod_eq_zero (mem_image_of_mem Prod.fst hz) (ite_eq_right hz')]
      simp [TorusWeak.ne, hC]
  have h := TorusWeak.run_add c (freeBlock p) ne
    (fun C => ∏ x ∈ C.image Prod.fst, (if col C x = ∅ then (1 : ℝ) else 0)) B
  rw [hsum, h1, h0] at h
  linarith only [h]

private theorem col_nonempty {B : Finset (ℤ × ℤ)} {x : ℤ} (hx : x ∈ B.image Prod.fst) : (col B x).Nonempty := by
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
  exact ⟨z.2, mem_col.2 hz⟩

/-- The weights of the columns lie between `0` and `c + 4 c³`. -/
private theorem col_bounds {c : ℝ} (hc : 0 ≤ c) (h2 : c ≤ 2 / 5) (p : Fin 2) (B : Finset (ℤ × ℤ)) :
    ∀ x ∈ B.image Prod.fst, 0 ≤ emp c (freeL p) (col B x) ∧
      emp c (freeL p) (col B x) ≤ tot c (freeL p) (col B x) ∧ tot c (freeL p) (col B x) ≤ c + 4 * c ^ 3 :=
  fun _ hx => ⟨emp_nonneg hc _ _, emp_le_tot hc _ _, tot_free_le hc h2 p (col_nonempty hx)⟩

private theorem row_of_min (p : Fin 2) {a k : ℤ} (h : min a (lineStep p a) = k) : a = k ∨ a = lineStep p k := by
  rcases min_choice a (lineStep p a) with h1 | h1
  · exact Or.inl (h1.symm.trans h)
  · refine Or.inr ?_
    rw [← h, h1, lineStep_lineStep]

/-- If `B` meets one pair of rows, its rows lie in one pair. -/
private theorem one_pair (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) (hm : rowPairs p B ≤ 1) :
    ∃ y : ℤ, ∀ x, col B x ⊆ {y, lineStep (p + 1) y} := by
  have h1 : rowPairs p B = 1 := le_antisymm hm (card_pos.2 (hB.image _))
  obtain ⟨y, hy⟩ := card_eq_one.1 h1
  refine ⟨y, fun x a ha => ?_⟩
  have h := mem_image_of_mem (fun z : ℤ × ℤ => min z.2 (lineStep (p + 1) z.2)) (mem_col.1 ha)
  rw [hy, mem_singleton] at h
  rw [mem_insert, mem_singleton]
  exact row_of_min (p + 1) h

private theorem two_pairs (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) (hm : rowPairs p B ≤ 2) :
    ∃ y w : ℤ, ∀ x, col B x ⊆ {y, lineStep (p + 1) y, w, lineStep (p + 1) w} := by
  have h1 : 1 ≤ rowPairs p B := card_pos.2 (hB.image _)
  have h2 : ∃ y w : ℤ, B.image (fun z : ℤ × ℤ => min z.2 (lineStep (p + 1) z.2)) ⊆ {y, w} := by
    rcases (show rowPairs p B = 1 ∨ rowPairs p B = 2 by omega) with h | h
    · obtain ⟨y, hy⟩ := card_eq_one.1 h
      exact ⟨y, y, by rw [hy]; simp⟩
    · obtain ⟨y, w, _, hy⟩ := card_eq_two.1 h
      exact ⟨y, w, hy.subset⟩
  obtain ⟨y, w, h⟩ := h2
  refine ⟨y, w, fun x a ha => ?_⟩
  have h' := h (mem_image_of_mem (fun z : ℤ × ℤ => min z.2 (lineStep (p + 1) z.2)) (mem_col.1 ha))
  rw [mem_insert, mem_singleton] at h'
  simp only [mem_insert, mem_singleton]
  rcases h' with h' | h'
  · rcases row_of_min (p + 1) h' with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
  · rcases row_of_min (p + 1) h' with h3 | h3
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h3))

/-- In one pair of rows a column is a single site or a pair. -/
private theorem col_type (c : ℝ) (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) (hm : rowPairs p B ≤ 1) :
    ∀ x ∈ B.image Prod.fst,
      (tot c (freeL p) (col B x) = c + 4 * c ^ 3 ∧ emp c (freeL p) (col B x) = c + c ^ 3) ∨
      (tot c (freeL p) (col B x) = c ^ 2 + 12 * c ^ 4 ∧ emp c (freeL p) (col B x) = c ^ 2 + 2 * c ^ 4) := by
  intro x hx
  obtain ⟨y, hy⟩ := one_pair p hB hm
  have hs := col_nonempty hx
  have h := hy x
  by_cases h1 : y ∈ col B x
  · by_cases h2 : lineStep (p + 1) y ∈ col B x
    · have e : col B x = {y, lineStep (p + 1) y} :=
        Subset.antisymm h (insert_subset h1 (singleton_subset_iff.2 h2))
      rw [e]
      exact Or.inr (free_double c p y)
    · have e : col B x = {y} := by
        refine Subset.antisymm (fun a ha => ?_) (singleton_subset_iff.2 h1)
        have h3 := h ha
        rw [mem_insert, mem_singleton] at h3
        rcases h3 with h3 | h3
        · exact mem_singleton.2 h3
        · exact absurd (h3 ▸ ha) h2
      rw [e]
      exact Or.inl (free_single c p y)
  · have e : col B x = {lineStep (p + 1) y} := by
      have h3 : ∀ a ∈ col B x, a = lineStep (p + 1) y := fun a ha => by
        have h3 := h ha
        rw [mem_insert, mem_singleton] at h3
        rcases h3 with h3 | h3
        · exact absurd (h3 ▸ ha) h1
        · exact h3
      obtain ⟨a, ha⟩ := hs
      refine Subset.antisymm (fun b hb => mem_singleton.2 (h3 b hb)) (singleton_subset_iff.2 ?_)
      exact h3 a ha ▸ ha
    rw [e]
    exact Or.inl (free_single c p _)

/-! ## Products over the columns -/

/-- Many columns: only the total weights count. -/
private theorem prod_sub_le_pow {X : Finset ℤ} {t z : ℤ → ℝ} {M : ℝ} (h : ∀ x ∈ X, 0 ≤ z x ∧ z x ≤ t x ∧ t x ≤ M)
    (hM0 : 0 ≤ M) (hM : M ≤ 1) {n : ℕ} (hn : n ≤ X.card) : ∏ x ∈ X, t x - ∏ x ∈ X, z x ≤ M ^ n := by
  have h0 : 0 ≤ ∏ x ∈ X, z x := prod_nonneg fun x hx => (h x hx).1
  have h1 : ∏ x ∈ X, t x ≤ ∏ _x ∈ X, M :=
    prod_le_prod₀ (fun x hx => (h x hx).1.trans (h x hx).2.1) fun x hx => (h x hx).2.2
  rw [prod_const] at h1
  have h2 := pow_le_pow_of_le_one hM0 hM hn
  linarith only [h0, h1, h2]

/-- Bounds for one, two and three columns, and one for four or more, give a bound for all sets of columns. -/
private theorem prod_sub_le_cases {X : Finset ℤ} {t z : ℤ → ℝ} {M K : ℝ}
    (h : ∀ x ∈ X, 0 ≤ z x ∧ z x ≤ t x ∧ t x ≤ M) (hM0 : 0 ≤ M) (hM : M ≤ 1) (hX : X.Nonempty)
    (h1 : ∀ x ∈ X, t x - z x ≤ K) (h2 : ∀ x ∈ X, ∀ y ∈ X, t x * t y - z x * z y ≤ K)
    (h3 : ∀ x ∈ X, ∀ y ∈ X, ∀ w ∈ X, t x * t y * t w - z x * z y * z w ≤ K) (h4 : M ^ 4 ≤ K) :
    ∏ x ∈ X, t x - ∏ x ∈ X, z x ≤ K := by
  have hpos : 1 ≤ X.card := card_pos.2 hX
  rcases (show X.card = 1 ∨ X.card = 2 ∨ X.card = 3 ∨ 4 ≤ X.card by omega) with hc | hc | hc | hc
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hc
    rw [prod_singleton, prod_singleton]
    exact h1 a (mem_singleton_self a)
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
    rw [prod_pair hab, prod_pair hab]
    exact h2 a (by simp) b (by simp)
  · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.1 hc
    have e : ∀ f : ℤ → ℝ, ∏ x ∈ ({a, b, d} : Finset ℤ), f x = f a * f b * f d := fun f => by
      rw [prod_insert (by simp [hab, had]), prod_pair hbd, mul_assoc]
    rw [e, e]
    exact h3 a (by simp) b (by simp) d (by simp)
  · exact (prod_sub_le_pow h hM0 hM hc).trans h4

/-- A bound for one column, one for two columns and one for three or more give a bound for all sets of columns. -/
private theorem prod_sub_le_three {X : Finset ℤ} {t z : ℤ → ℝ} {M K : ℝ}
    (h : ∀ x ∈ X, 0 ≤ z x ∧ z x ≤ t x ∧ t x ≤ M) (hM0 : 0 ≤ M) (hM : M ≤ 1) (hX : X.Nonempty)
    (h1 : ∀ x ∈ X, t x - z x ≤ K) (h2 : ∀ x ∈ X, ∀ y ∈ X, t x * t y - z x * z y ≤ K) (h3 : M ^ 3 ≤ K) :
    ∏ x ∈ X, t x - ∏ x ∈ X, z x ≤ K := by
  have hpos : 1 ≤ X.card := card_pos.2 hX
  rcases (show X.card = 1 ∨ X.card = 2 ∨ 3 ≤ X.card by omega) with hc | hc | hc
  · obtain ⟨a, rfl⟩ := card_eq_one.1 hc
    rw [prod_singleton, prod_singleton]
    exact h1 a (mem_singleton_self a)
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
    rw [prod_pair hab, prod_pair hab]
    exact h2 a (by simp) b (by simp)
  · exact (prod_sub_le_pow h hM0 hM hc).trans h3

/-! ## Numbers for `q ≥ 3` -/

private theorem hop_large {q : ℕ} (hq : 3 ≤ q) : 0 ≤ hop q ∧ hop q ≤ 3 / 10 ∧ hop q ≤ 1 / (q : ℝ) := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  unfold hop
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hd]
    have h := mul_nonneg (sub_nonneg.2 h3) (show (0 : ℝ) ≤ 3 * q - 1 by linarith only [h3])
    linarith only [h]
  · rw [div_le_div_iff₀ hd (by linarith only [h3])]
    linarith only

private theorem large_M {c : ℝ} (hc : 0 ≤ c) (h : c ≤ 3 / 10) :
    0 ≤ c + 4 * c ^ 3 ∧ c + 4 * c ^ 3 ≤ 1 ∧ (c + 4 * c ^ 3) ^ 3 ≤ c ^ 2 := by
  have h2 : c ^ 2 ≤ 9 / 100 := (pow_le_pow_left₀ hc h 2).trans_eq (by norm_num)
  have h3 : c ^ 3 ≤ 27 / 1000 := (pow_le_pow_left₀ hc h 3).trans_eq (by norm_num)
  have h0 : 0 ≤ c ^ 3 := pow_nonneg hc 3
  refine ⟨by linarith only [hc, h0], by linarith only [h, h3], ?_⟩
  have h4 : c + 4 * c ^ 3 ≤ c * (34 / 25) := by
    have h5 := mul_le_mul_of_nonneg_left h2 hc
    linarith only [h5]
  have h6 := pow_le_pow_left₀ (show 0 ≤ c + 4 * c ^ 3 by linarith only [hc, h0]) h4 3
  have h7 : (c * (34 / 25)) ^ 3 = c ^ 2 * (c * (34 / 25) ^ 3) := by ring
  have h8 : c * (34 / 25) ^ 3 ≤ 1 := by linarith only [h]
  have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg c)
  linarith only [h6, h7, h9]

private theorem large_M_half {c : ℝ} (hc : 0 ≤ c) (h : c ≤ 3 / 10) : c + 4 * c ^ 3 ≤ 1 / 2 := by
  have h3 : c ^ 3 ≤ 27 / 1000 := (pow_le_pow_left₀ hc h 3).trans_eq (by norm_num)
  linarith only [h, h3]

/-- One pair of rows: one column, and two columns. -/
private theorem large_one {c : ℝ} (hc : 0 ≤ c) (h : c ≤ 3 / 10) :
    (c + 4 * c ^ 3) - (c + c ^ 3) ≤ c ^ 2 ∧
    (c ^ 2 + 12 * c ^ 4) - (c ^ 2 + 2 * c ^ 4) ≤ c ^ 2 ∧
    (c + 4 * c ^ 3) * (c + 4 * c ^ 3) - (c + c ^ 3) * (c + c ^ 3) ≤ c ^ 2 ∧
    (c + 4 * c ^ 3) * (c ^ 2 + 12 * c ^ 4) - (c + c ^ 3) * (c ^ 2 + 2 * c ^ 4) ≤ c ^ 2 ∧
    (c ^ 2 + 12 * c ^ 4) * (c ^ 2 + 12 * c ^ 4) - (c ^ 2 + 2 * c ^ 4) * (c ^ 2 + 2 * c ^ 4) ≤ c ^ 2 := by
  have h2 : c ^ 2 ≤ 9 / 100 := (pow_le_pow_left₀ hc h 2).trans_eq (by norm_num)
  have h0 : 0 ≤ c ^ 2 := sq_nonneg c
  -- a term `c ^ 2 * r` with `r ≤ 1`
  have key : ∀ r : ℝ, r ≤ 1 → c ^ 2 * r ≤ c ^ 2 := fun r hr => mul_le_of_le_one_right h0 hr
  have p3 : c ^ 3 ≤ 27 / 1000 := (pow_le_pow_left₀ hc h 3).trans_eq (by norm_num)
  have p4 : c ^ 4 ≤ 81 / 10000 := (pow_le_pow_left₀ hc h 4).trans_eq (by norm_num)
  have p5 : c ^ 5 ≤ 243 / 100000 := (pow_le_pow_left₀ hc h 5).trans_eq (by norm_num)
  have p6 : c ^ 6 ≤ 729 / 1000000 := (pow_le_pow_left₀ hc h 6).trans_eq (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (key (3 * c) (by linarith only [h]))
    ring
  · refine le_trans (le_of_eq ?_) (key (10 * c ^ 2) (by linarith only [h2]))
    ring
  · refine le_trans (le_of_eq ?_) (key (6 * c ^ 2 + 15 * c ^ 4) (by linarith only [h2, p4]))
    ring
  · refine le_trans (le_of_eq ?_) (key (13 * c ^ 3 + 46 * c ^ 5) (by linarith only [p3, p5]))
    ring
  · refine le_trans (le_of_eq ?_) (key (20 * c ^ 4 + 140 * c ^ 6) (by linarith only [p4, p6]))
    ring

private theorem large_two {q : ℕ} (hq : 3 ≤ q) : 3 * hop q ^ 2 ≤ (1 + 1 / (q : ℝ) ^ 2) ^ 2 / 4 := by
  rcases (show q = 3 ∨ 4 ≤ q by omega) with h | h
  · subst h
    unfold hop
    norm_num
  · have h4 : (4 : ℝ) ≤ q := by exact_mod_cast h
    have hc : hop q ≤ 1 / 4 := by
      refine (hop_large hq).2.2.trans ?_
      exact one_div_le_one_div_of_le (by norm_num) h4
    have h2 : hop q ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ (hop_large hq).1 hc 2).trans_eq (by norm_num)
    have h6 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
    have h7 := pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right h6 : (1 : ℝ) ≤ 1 + 1 / (q : ℝ) ^ 2) 2
    rw [one_pow] at h7
    linarith only [h2, h7]

/-- Two factors taken out of a product over the columns. -/
private theorem prod_twin_split {X : Finset ℤ} {x x' : ℤ} (hx : x ∈ X) (hx' : x' ∈ X) (hne : x ≠ x') (f : ℤ → ℝ) :
    ∏ a ∈ X, f a = f x * f x' * ∏ a ∈ (X.erase x).erase x', f a := by
  rw [mul_assoc, mul_prod_erase (X.erase x) f (mem_erase.2 ⟨hne.symm, hx'⟩), mul_prod_erase X f hx]

/-! ## The bounds -/

/-- **Qubits, any set.** -/
theorem free_two_le (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) {m : ℕ} (hm : rowPairs p B ≤ m) :
    run (2 / 5) (freeBlock p) ne B ≤ if m ≤ 1 then 32 / 125 else if m = 2 then 12 / 25 else 82 / 125 := by
  have hc : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hb := col_bounds hc le_rfl p B
  have hM : (2 / 5 : ℝ) + 4 * (2 / 5) ^ 3 = 82 / 125 := by norm_num
  rw [hM] at hb
  have hX : (B.image Prod.fst).Nonempty := hB.image _
  rw [run_free_eq]
  split_ifs with h1 h2
  · have ht := col_type (2 / 5) p hB (hm.trans h1)
    have e1 : (2 / 5 : ℝ) + (2 / 5) ^ 3 = 58 / 125 := by norm_num
    have e2 : (2 / 5 : ℝ) ^ 2 + 12 * (2 / 5) ^ 4 = 292 / 625 := by norm_num
    have e3 : (2 / 5 : ℝ) ^ 2 + 2 * (2 / 5) ^ 4 = 132 / 625 := by norm_num
    rw [hM, e1, e2, e3] at ht
    refine prod_sub_le_cases hb (by norm_num) (by norm_num) hX (fun x hx => ?_) (fun x hx y hy => ?_)
      (fun x hx y hy w hw => ?_) (by norm_num)
    · rcases ht x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
    · rcases ht x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases ht y hy with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [a, b, a', b'] <;> norm_num
    · rcases ht x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases ht y hy with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rcases ht w hw with ⟨a'', b''⟩ | ⟨a'', b''⟩ <;> rw [a, b, a', b', a'', b''] <;> norm_num
  · obtain ⟨y, w, h⟩ := two_pairs p hB (show rowPairs p B ≤ 2 by omega)
    have h3 : ∀ x ∈ B.image Prod.fst, tot (2 / 5) (freeL p) (col B x) - emp (2 / 5) (freeL p) (col B x) ≤ 12 / 25 :=
      fun x hx => (free_two_pairs hc le_rfl p y w (col_nonempty hx) (h x)).1.trans_eq (by norm_num)
    have hpos : 1 ≤ (B.image Prod.fst).card := card_pos.2 hX
    rcases (show (B.image Prod.fst).card = 1 ∨ 2 ≤ (B.image Prod.fst).card by omega) with hk | hk
    · obtain ⟨a, ha⟩ := card_eq_one.1 hk
      rw [ha, prod_singleton, prod_singleton]
      exact h3 a (by rw [ha]; exact mem_singleton_self a)
    · exact (prod_sub_le_pow hb (by norm_num) (by norm_num) hk).trans (by norm_num)
  · have hpos : 1 ≤ (B.image Prod.fst).card := card_pos.2 hX
    exact (prod_sub_le_pow hb (by norm_num) (by norm_num) hpos).trans (by norm_num)

/-- **Qubits, two equal columns.** -/
theorem free_two_twin_le (p : Fin 2) {B : Finset (ℤ × ℤ)} {x x' : ℤ} (hx : x ≠ x') (hB : (col B x).Nonempty)
    (h : col B x = col B x') {m : ℕ} (hm : rowPairs p B ≤ m) :
    run (2 / 5) (freeBlock p) ne B ≤ if m ≤ 1 then 672 / 3125 else if m = 2 then 48 / 125 else 6724 / 15625 := by
  have hc : (0 : ℝ) ≤ 2 / 5 := by norm_num
  have hb := col_bounds hc le_rfl p B
  have hM : (2 / 5 : ℝ) + 4 * (2 / 5) ^ 3 = 82 / 125 := by norm_num
  rw [hM] at hb
  have hxX : x ∈ B.image Prod.fst := by
    obtain ⟨a, ha⟩ := hB
    exact mem_image.2 ⟨(x, a), mem_col.1 ha, rfl⟩
  have hx'X : x' ∈ B.image Prod.fst := by
    obtain ⟨a, ha⟩ := h ▸ hB
    exact mem_image.2 ⟨(x', a), mem_col.1 ha, rfl⟩
  have hBne : B.Nonempty := by
    obtain ⟨a, ha, -⟩ := mem_image.1 hxX
    exact ⟨a, ha⟩
  rw [run_free_eq, prod_twin_split hxX hx'X hx, prod_twin_split hxX hx'X hx (fun a => emp _ _ (col B a)), ← h]
  have hR : ∀ a ∈ ((B.image Prod.fst).erase x).erase x', a ∈ B.image Prod.fst := fun a ha =>
    mem_of_mem_erase (mem_of_mem_erase ha)
  generalize hRdef : ((B.image Prod.fst).erase x).erase x' = R at hR ⊢
  have hbR := fun a ha => hb a (hR a ha)
  obtain ⟨hz0, hzt, htM⟩ := hb x hxX
  have hR0 : 0 ≤ ∏ a ∈ R, emp (2 / 5) (freeL p) (col B a) := prod_nonneg fun a ha => (hbR a ha).1
  -- the weights of the other columns only matter through their number
  have hmany : ∀ n ≤ R.card, tot (2 / 5) (freeL p) (col B x) * tot (2 / 5) (freeL p) (col B x) *
        (∏ a ∈ R, tot (2 / 5) (freeL p) (col B a)) -
      emp (2 / 5) (freeL p) (col B x) * emp (2 / 5) (freeL p) (col B x) *
        (∏ a ∈ R, emp (2 / 5) (freeL p) (col B a)) ≤ (82 / 125) ^ (n + 2) := by
    intro n hn
    have h1 : ∏ a ∈ R, tot (2 / 5) (freeL p) (col B a) ≤ (82 / 125) ^ n := by
      have h1 : ∏ a ∈ R, tot (2 / 5) (freeL p) (col B a) ≤ ∏ _a ∈ R, (82 / 125 : ℝ) :=
        prod_le_prod₀ (fun a ha => (hbR a ha).1.trans (hbR a ha).2.1) fun a ha => (hbR a ha).2.2
      rw [prod_const] at h1
      exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    have h2 : tot (2 / 5) (freeL p) (col B x) * tot (2 / 5) (freeL p) (col B x) *
        (∏ a ∈ R, tot (2 / 5) (freeL p) (col B a)) ≤ 82 / 125 * (82 / 125) * (82 / 125) ^ n :=
      mul_le_mul (mul_le_mul htM htM (hz0.trans hzt) (by norm_num)) h1
        (prod_nonneg fun a ha => (hbR a ha).1.trans (hbR a ha).2.1) (by norm_num)
    have h3 := mul_nonneg (mul_nonneg hz0 hz0) hR0
    rw [pow_add, pow_two, mul_comm ((82 / 125 : ℝ) ^ n)]
    linarith only [h2, h3]
  split_ifs with h1 h2
  · have ht := col_type (2 / 5) p hBne (hm.trans h1)
    have e1 : (2 / 5 : ℝ) + (2 / 5) ^ 3 = 58 / 125 := by norm_num
    have e2 : (2 / 5 : ℝ) ^ 2 + 12 * (2 / 5) ^ 4 = 292 / 625 := by norm_num
    have e3 : (2 / 5 : ℝ) ^ 2 + 2 * (2 / 5) ^ 4 = 132 / 625 := by norm_num
    rw [hM, e1, e2, e3] at ht
    rcases (show R.card = 0 ∨ R.card = 1 ∨ 2 ≤ R.card by omega) with hk | hk | hk
    · rw [card_eq_zero.1 hk, prod_empty, prod_empty, mul_one, mul_one]
      rcases ht x hxX with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
    · obtain ⟨w, hw⟩ := card_eq_one.1 hk
      have hwX := hR w (by rw [hw]; exact mem_singleton_self w)
      rw [hw, prod_singleton, prod_singleton]
      rcases ht x hxX with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases ht w hwX with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        rw [a, b, a', b'] <;> norm_num
    · exact (hmany 2 hk).trans (by norm_num)
  · obtain ⟨y, w, hyw⟩ := two_pairs p hBne (show rowPairs p B ≤ 2 by omega)
    rcases (show R.card = 0 ∨ 1 ≤ R.card by omega) with hk | hk
    · rw [card_eq_zero.1 hk, prod_empty, prod_empty, mul_one, mul_one, ← pow_two, ← pow_two]
      exact (free_two_pairs hc le_rfl p y w hB (hyw x)).2.trans_eq (by norm_num)
    · exact (hmany 1 hk).trans (by norm_num)
  · exact (hmany 0 (Nat.zero_le _)).trans (by norm_num)

/-- **`q ≥ 3`, any set.** -/
theorem free_large_le {q : ℕ} (hq : 3 ≤ q) (p : Fin 2) {B : Finset (ℤ × ℤ)} (hB : B.Nonempty) {m : ℕ}
    (hm : rowPairs p B ≤ m) :
    run (hop q) (freeBlock p) ne B ≤
      if m ≤ 1 then 1 / (q : ℝ) ^ 2 else if m = 2 then (1 + 1 / (q : ℝ) ^ 2) ^ 2 / 4 else 1 / 2 := by
  obtain ⟨hc, hc3, hcq⟩ := hop_large hq
  have h2 : hop q ≤ 2 / 5 := hc3.trans (by norm_num)
  have hb := col_bounds hc h2 p B
  have hX : (B.image Prod.fst).Nonempty := hB.image _
  have hpos : 1 ≤ (B.image Prod.fst).card := card_pos.2 hX
  rw [run_free_eq]
  obtain ⟨hM0, hM, hM3⟩ := large_M hc hc3
  split_ifs with h1 h2'
  · have ht := col_type (hop q) p hB (hm.trans h1)
    obtain ⟨k1, k2, k3, k4, k5⟩ := large_one hc hc3
    have hq2 : hop q ^ 2 ≤ 1 / (q : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ hc hcq 2
      rwa [div_pow, one_pow] at h
    refine prod_sub_le_three hb hM0 hM hX (fun x hx => ?_) (fun x hx y hy => ?_) (hM3.trans hq2)
    · rcases ht x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact k1.trans hq2
      · exact k2.trans hq2
    · rcases ht x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases ht y hy with ⟨a', b'⟩ | ⟨a', b'⟩ <;> rw [a, b, a', b']
      · exact k3.trans hq2
      · exact k4.trans hq2
      · rw [mul_comm (hop q ^ 2 + 12 * hop q ^ 4), mul_comm (hop q ^ 2 + 2 * hop q ^ 4)]
        exact k4.trans hq2
      · exact k5.trans hq2
  · obtain ⟨y, w, h⟩ := two_pairs p hB (show rowPairs p B ≤ 2 by omega)
    have h3 := large_two hq
    rcases (show (B.image Prod.fst).card = 1 ∨ 2 ≤ (B.image Prod.fst).card by omega) with hk | hk
    · obtain ⟨a, ha⟩ := card_eq_one.1 hk
      rw [ha, prod_singleton, prod_singleton]
      exact (free_two_pairs hc h2 p y w (col_nonempty (by rw [ha]; exact mem_singleton_self a)) (h a)).1.trans h3
    · have h4 : (hop q + 4 * hop q ^ 3) ^ 2 ≤ 1 / 4 :=
        (pow_le_pow_left₀ hM0 (large_M_half hc hc3) 2).trans_eq (by norm_num)
      have h5 : (1 : ℝ) / 4 ≤ (1 + 1 / (q : ℝ) ^ 2) ^ 2 / 4 := by
        have h6 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
        have h7 := pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right h6 : (1 : ℝ) ≤ 1 + 1 / (q : ℝ) ^ 2) 2
        rw [one_pow] at h7
        linarith only [h7]
      exact (prod_sub_le_pow hb hM0 hM hk).trans (h4.trans h5)
  · have h3 := prod_sub_le_pow hb hM0 hM hpos
    rw [pow_one] at h3
    exact h3.trans (large_M_half hc hc3)

end StrongDesign.GridAdditive.Side

end
