import Mathlib

/-!
# The mean inverse number of occupied pairs

`2m` points are divided into `m` pairs, and `W` is a uniformly random set of `w` points. A pair is occupied if it
contains a point of `W`. The mean of `1 / (number of occupied pairs)` is `invOcc m w = S / C(2m, w)` with
`S = ∑_{j = 1}^m C(2j, w) / j`.

## Main results

* `sum_inv_card_image`: the formula for the mean.
* `invOcc_sub_le`: `invOcc m w - invOcc m w' ≤ 1/w - 1/w'` for `1 ≤ w ≤ w' ≤ 2m`.
-/

open Finset

noncomputable section

namespace StrongDesign.PairCount

/-- `∑_{j = 1}^m C(2j, w) / j`. -/
def occSum (m w : ℕ) : ℝ := ∑ j ∈ range m, ((2 * (j + 1)).choose w : ℝ) / (j + 1)

theorem occSum_succ (m w : ℕ) : occSum (m + 1) w = occSum m w + ((2 * (m + 1)).choose w : ℝ) / (m + 1) :=
  sum_range_succ _ _

/-! ## Two inequalities for the sum -/

theorem pascal (a b : ℕ) : ((a + 1).choose (b + 1) : ℝ) = a.choose b + a.choose (b + 1) := by
  exact_mod_cast Nat.choose_succ_succ a b

theorem choose_convex (a v : ℕ) : 2 * ((a + 1).choose v : ℝ) ≤ (a + 2).choose v + a.choose v := by
  cases v with
  | zero => simp only [Nat.choose_zero_right, Nat.cast_one]; norm_num
  | succ t =>
    have h1 := pascal (a + 1) t
    have h2 := pascal a t
    have h3 : (a.choose t : ℝ) ≤ (a + 1).choose t := by exact_mod_cast Nat.choose_le_succ a t
    linarith only [h1, h2, h3]

theorem occSum_le (m v : ℕ) :
    2 * ((v : ℝ) + 1) * occSum m (v + 1) ≤ (2 * m + 1).choose (v + 1) + (2 * m).choose (v + 1) := by
  induction m with
  | zero =>
    simp only [occSum, range_zero, sum_empty, mul_zero]
    positivity
  | succ m ih =>
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : ((2 * m + 1 : ℕ) + 1 : ℝ) * (2 * m + 1).choose v = (2 * (m + 1)).choose (v + 1) * ((v : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (2 * m + 1) v
    push_cast at h1
    have h2 : 2 * ((v : ℝ) + 1) * (((2 * (m + 1)).choose (v + 1) : ℝ) / (m + 1)) = 4 * (2 * m + 1).choose v := by
      rw [mul_div_assoc', div_eq_iff hm.ne']
      linarith only [h1]
    have p1 := pascal (2 * m + 2) v
    have p2 := pascal (2 * m + 1) v
    have p3 := pascal (2 * m) v
    have hc := choose_convex (2 * m) v
    rw [occSum_succ, mul_add, h2]
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e1]
    linarith only [ih, p1, p2, p3, hc]

theorem occSum_step (m v : ℕ) :
    ((v : ℝ) + 1) * ((2 * (m : ℝ) - (v + 1)) * occSum m (v + 1) - (v + 2) * occSum m (v + 2)) ≤
      (2 * m).choose (v + 2) := by
  induction m with
  | zero =>
    simp only [occSum, range_zero, sum_empty, mul_zero, sub_zero]
    positivity
  | succ m ih =>
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : ((2 * (m + 1)).choose (v + 2) : ℝ) * ((v : ℝ) + 2) =
        (2 * (m + 1)).choose (v + 1) * (2 * ((m : ℝ) + 1) - (v + 1)) := by
      have h := Nat.choose_succ_right_eq (2 * (m + 1)) (v + 1)
      rcases le_or_gt (v + 1) (2 * (m + 1)) with hle | hlt
      · have h' := congrArg (Nat.cast (R := ℝ)) h
        push_cast [Nat.cast_sub hle] at h'
        linarith only [h']
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have h2 : (2 * ((m : ℝ) + 1) - (v + 1)) * (((2 * (m + 1)).choose (v + 1) : ℝ) / (m + 1)) =
        (v + 2) * (((2 * (m + 1)).choose (v + 2) : ℝ) / (m + 1)) := by
      rw [mul_div_assoc', mul_div_assoc']
      congr 1
      linarith only [h1]
    have hs := occSum_le m v
    have p1 := pascal (2 * m + 1) (v + 1)
    have p2 := pascal (2 * m) (v + 1)
    have e1 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [occSum_succ, occSum_succ]
    push_cast
    have e : ((v : ℝ) + 1) * ((2 * ((m : ℝ) + 1) - (v + 1)) *
          (occSum m (v + 1) + ((2 * (m + 1)).choose (v + 1) : ℝ) / (m + 1)) -
          (v + 2) * (occSum m (v + 2) + ((2 * (m + 1)).choose (v + 2) : ℝ) / (m + 1))) =
        ((v : ℝ) + 1) * ((2 * (m : ℝ) - (v + 1)) * occSum m (v + 1) - (v + 2) * occSum m (v + 2)) +
          2 * ((v : ℝ) + 1) * occSum m (v + 1) := by
      linear_combination ((v : ℝ) + 1) * h2
    rw [e, e1]
    linarith only [ih, hs, p1, p2]

/-! ## The mean -/

/-- The mean of `1 / (number of occupied pairs)` for a uniform set of `w` out of `2m` points in `m` pairs. -/
def invOcc (m w : ℕ) : ℝ := occSum m w / (2 * m).choose w

theorem invOcc_sub_succ_le {m w : ℕ} (hw : 1 ≤ w) (hwm : w < 2 * m) :
    invOcc m w - invOcc m (w + 1) ≤ 1 / (w : ℝ) - 1 / ((w + 1 : ℕ) : ℝ) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hC : (0 : ℝ) < (2 * m).choose (v + 1) := by exact_mod_cast Nat.choose_pos hwm.le
  have hD : (0 : ℝ) < 2 * (m : ℝ) - (v + 1) := by
    have : ((v + 1 : ℕ) : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast hwm
    push_cast at this
    linarith only [this]
  have hv : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  have hv2 : (0 : ℝ) < (v : ℝ) + 2 := by positivity
  have h1 : ((2 * m).choose (v + 2) : ℝ) = (2 * m).choose (v + 1) * (2 * (m : ℝ) - (v + 1)) / (v + 2) := by
    rw [eq_div_iff hv2.ne']
    have h' := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (2 * m) (v + 1))
    push_cast [Nat.cast_sub hwm.le] at h'
    linarith only [h']
  have hs := occSum_step m v
  rw [h1] at hs
  set C : ℝ := ((2 * m).choose (v + 1) : ℝ)
  set D : ℝ := 2 * (m : ℝ) - (v + 1)
  have e : invOcc m (v + 1) - invOcc m (v + 1 + 1) = (D * occSum m (v + 1) - (v + 2) * occSum m (v + 2)) / (C * D) := by
    change occSum m (v + 1) / C - occSum m (v + 2) / ((2 * m).choose (v + 2) : ℝ) = _
    rw [h1]
    field_simp
  rw [e, div_le_iff₀ (mul_pos hC hD)]
  have e2 : (1 / ((v + 1 : ℕ) : ℝ) - 1 / ((v + 1 + 1 : ℕ) : ℝ)) * (C * D) = C * D / (v + 2) / (v + 1) := by
    push_cast
    field_simp
    ring
  rw [e2, le_div_iff₀ hv]
  linarith only [hs]

/-- The mean inverse number of occupied pairs decreases at most as fast as `1/w`. -/
theorem invOcc_sub_le {m w w' : ℕ} (hw : 1 ≤ w) (h : w ≤ w') (hw' : w' ≤ 2 * m) :
    invOcc m w - invOcc m w' ≤ 1 / (w : ℝ) - 1 / (w' : ℝ) := by
  induction w', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := invOcc_sub_succ_le (m := m) (hw.trans hk) (by omega)
    linarith only [h1, h2]

/-- The sets of `w ≥ 1` points inside the pairs of `J`, weighted by the inverse number of occupied pairs. The map `h`
sends a point to its pair. -/
theorem sum_inv_card_image {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι] (h : α → ι) {w : ℕ}
    (hw : 1 ≤ w) (m : ℕ) : ∀ J : Finset ι, J.card = m →
      (∀ J' ⊆ J, (univ.filter fun x => h x ∈ J').card = 2 * J'.card) →
      ∑ W ∈ (univ.filter fun x => h x ∈ J).powersetCard w, 1 / ((W.image h).card : ℝ) = occSum m w := by
  induction m with
  | zero =>
    intro J hJ _
    rw [card_eq_zero] at hJ
    subst hJ
    have : (univ.filter fun x => h x ∈ (∅ : Finset ι)) = ∅ := by simp
    rw [this, powersetCard_eq_empty.2 (by rw [card_empty]; omega)]
    simp [occSum]
  | succ m ih =>
    intro J hJ hpair
    set P := (univ.filter fun x => h x ∈ J).powersetCard w with hP
    have hcard : (P.card : ℝ) = (2 * (m + 1)).choose w := by
      rw [hP, card_powersetCard, hpair J (Subset.refl _), hJ]
    have hmem : ∀ W ∈ P, W.image h ⊆ J ∧ 0 < (W.image h).card := by
      intro W hW
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hW
      refine ⟨fun i hi => ?_, card_pos.2 ((card_pos.1 (by omega : 0 < W.card)).image h)⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      exact (mem_filter.1 (h1 hx)).2
    -- the sets that avoid the pair `i`
    have hav : ∀ i ∈ J, (univ.filter fun x => h x ∈ J.erase i).powersetCard w = P.filter fun W => i ∉ W.image h := by
      intro i _
      ext W
      simp only [hP, mem_filter, mem_powersetCard, subset_iff, mem_univ, true_and, mem_erase, mem_image, not_exists,
        not_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun x hx => (h1 hx).2, h2⟩, fun x hx => (h1 hx).1⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun x hx => ⟨h3 x hx, h1 hx⟩, h2⟩
    have hsum : ∑ i ∈ J, ∑ W ∈ (univ.filter fun x => h x ∈ J.erase i).powersetCard w, 1 / ((W.image h).card : ℝ) =
        ((m : ℝ) + 1) * occSum m w := by
      rw [sum_congr rfl fun i hi => ih (J.erase i) (by rw [card_erase_of_mem hi, hJ]; rfl)
        fun J' hJ' => hpair J' (hJ'.trans (erase_subset _ _)), sum_const, hJ, nsmul_eq_mul]
      push_cast
      ring
    rw [sum_congr rfl fun i hi => by rw [hav i hi, sum_filter], sum_comm] at hsum
    have hW : ∀ W ∈ P, (∑ i ∈ J, if i ∉ W.image h then 1 / ((W.image h).card : ℝ) else 0) =
        ((m : ℝ) + 1) * (1 / ((W.image h).card : ℝ)) - 1 := by
      intro W hWP
      obtain ⟨h1, h2⟩ := hmem W hWP
      have h2' : ((W.image h).card : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
      have h3 : ((J.filter fun i => i ∉ W.image h).card : ℝ) = (m : ℝ) + 1 - (W.image h).card := by
        rw [filter_notMem_eq_sdiff, card_sdiff_of_subset h1, hJ, Nat.cast_sub (by rw [← hJ]; exact card_le_card h1)]
        push_cast
        ring
      rw [← sum_filter, sum_const, nsmul_eq_mul, h3]
      field_simp
    rw [sum_congr rfl hW, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, hcard] at hsum
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [occSum_succ, eq_comm, ← sub_eq_iff_eq_add', eq_comm, div_eq_iff hm.ne'] 
    linarith only [hsum]

end StrongDesign.PairCount

end
