import RqcLean.Analysis.ExpLog
import Designs.Weak.Relative.HigherMoments.Merging.Partitions

/-!
# Relative-error `k`-designs: the potential

A partition of the sites changes at random: a gate that joins two blocks of `a` and `b` sites either merges them (with
probability `mergeP a b`) or takes its two ends out of their blocks and leaves them as one block of two sites. This file
defines a potential `potPhi` on partitions, the logarithm of a product of one factor `potZ m` per block of `m` sites,
and proves that `exp (a Φ)`, `0 ≤ a ≤ 1`, decreases on average by the factor `1 - a / 29` at every such step.

## Main results

* `potZ_merge_le`: the decrease of the product of the factors in one step. It is a finite table of inequalities,
  because `potZ m` and `splitLoss m` are constant for `m ≥ 5`.
* `exp_potPhi_merge_le_add`: the average decrease of `exp (a Φ)` for `0 ≤ a ≤ 1`. It still holds if a failed merge
  costs an additional `2 a / 58` for a gate with an end in a block of one site, and `4 a / 58` for other gates.
  `exp_potPhi_merge_le` is the case without this cost.
* `potPhi_nonneg`, `nBlocks_le_potPhi`, `potPhi_le`: the potential is between a quarter of the number of blocks and the
  number of blocks.

**Proof idea.** The factors `1.33, 1.70, 2.00, 2.19, 2.57` for blocks of `1, 2, 3, 4` and at least `5` sites satisfy `(1
− f) z(a + b) + f e^(g / 58) z(a − 1) z(2) z(b − 1) ≤ (1 − 2 / 58) z(a) z(b)`, where `f = splitLoss a + splitLoss b` is
the weight of a failed merge and `g` is `2` or `4` as above. This is the case `a = 1`. The other values of `a` follow,
because `x ↦ x ^ a` is concave.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-! ## The factor of a block -/

/-- The factor of a block of `m` sites: `1` for the empty block, and `1.33, 1.70, 2.00, 2.19, 2.57` for `1, 2, 3, 4` and
at least `5` sites. -/
def potZ : ℕ → ℝ
  | 0 => 1
  | 1 => 133 / 100
  | 2 => 170 / 100
  | 3 => 2
  | 4 => 219 / 100
  | _ => 257 / 100

/-- The potential of a partition: the sum of the logarithms of the factors of its blocks. -/
def potPhi (P : List (Finset (Fin n))) : ℝ := (P.map fun A => Real.log (potZ A.card)).sum

/-- Above five sites the factor does not depend on the size. -/
theorem potZ_eq {m : ℕ} (hm : 5 ≤ m) : potZ m = 257 / 100 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rfl

/-- The factor of a block is at least `1`. -/
theorem one_le_potZ (m : ℕ) : 1 ≤ potZ m := by
  unfold potZ
  split <;> norm_num

/-- The factor of a block is positive. -/
theorem potZ_pos (m : ℕ) : 0 < potZ m := one_pos.trans_le (one_le_potZ m)

/-- The factor of a nonempty block is at least `1.33`. -/
theorem le_potZ {m : ℕ} (hm : 1 ≤ m) : 133 / 100 ≤ potZ m := by
  unfold potZ
  split <;> first | omega | norm_num

/-- The factor of a block is at most `2.57`. -/
theorem potZ_le (m : ℕ) : potZ m ≤ 257 / 100 := by
  unfold potZ
  split <;> norm_num

/-- The contribution of a block to the potential is at most `1`. -/
theorem log_potZ_le_one (m : ℕ) : Real.log (potZ m) ≤ 1 := by
  rw [Real.log_le_iff_le_exp (potZ_pos m)]
  exact (potZ_le m).trans (by linarith only [Real.exp_one_gt_d9])

/-- The weight of a merge is a probability. -/
theorem mergeP_mem (a b : ℕ) : 0 ≤ mergeP a b ∧ mergeP a b ≤ 1 := by
  unfold mergeP splitLoss
  split_ifs <;> norm_num

/-! ## One step -/

/-- The additional cost of a failed merge in units of `1/58`: `2` if one of the blocks is a single site, `4`
otherwise. -/
def splitCost (a b : ℕ) : ℝ := if min a b ≤ 1 then 2 else 4

theorem splitCost_nonneg (a b : ℕ) : 0 ≤ splitCost a b := by
  unfold splitCost
  split_ifs <;> norm_num

/-- The table of inequalities behind `potZ_merge_le`, for blocks of at most six sites. -/
theorem potZ_merge_le_table {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ 6) (hb' : b ≤ 6) :
    mergeP a b * potZ (a + b) +
        (1 - mergeP a b) * (Real.exp (splitCost a b / 58) * (potZ (a - 1) * potZ 2 * potZ (b - 1))) ≤
      (1 - 1 / 29) * (potZ a * potZ b) := by
  have h2 : Real.exp (2 / 58) ≤ 1036 / 1000 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h4 : Real.exp (4 / 58) ≤ 10716 / 10000 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hE : Real.exp (splitCost a b / 58) ≤ if min a b ≤ 1 then 1036 / 1000 else 10716 / 10000 := by
    unfold splitCost
    split_ifs
    exacts [h2, h4]
  generalize Real.exp (splitCost a b / 58) = E at hE ⊢
  have z0 : potZ 0 = 1 := rfl
  have z1 : potZ 1 = 133 / 100 := rfl
  have z2 : potZ 2 = 170 / 100 := rfl
  have z3 : potZ 3 = 2 := rfl
  have z4 : potZ 4 = 219 / 100 := rfl
  interval_cases a <;> interval_cases b <;> norm_num [mergeP, splitLoss, z0, z1, z2, z3, z4, potZ_eq] at hE ⊢ <;>
    linarith only [hE]

/-- **The decrease of the product of the factors in one step**, for blocks of `a` and `b` sites. -/
theorem potZ_merge_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mergeP a b * potZ (a + b) +
        (1 - mergeP a b) * (Real.exp (splitCost a b / 58) * (potZ (a - 1) * potZ 2 * potZ (b - 1))) ≤
      (1 - 1 / 29) * (potZ a * potZ b) := by
  -- a block of more than six sites is like one of six sites
  have hz : ∀ m, potZ m = potZ (min m 6) := fun m => by
    rcases le_total m 6 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, potZ_eq (by omega), potZ_eq (by omega)]
  have hz1 : ∀ m, potZ (m - 1) = potZ (min m 6 - 1) := fun m => by
    rcases le_total m 6 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, potZ_eq (by omega), potZ_eq (by omega)]
  have hz2 : potZ (a + b) = potZ (min a 6 + min b 6) := by
    by_cases h : a ≤ 6 ∧ b ≤ 6
    · rw [min_eq_left h.1, min_eq_left h.2]
    · rw [potZ_eq (by omega), potZ_eq (by omega)]
  have hf : ∀ m, splitLoss m = splitLoss (min m 6) := fun m => by
    rcases le_total m 6 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, splitLoss, splitLoss, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  have hc : splitCost a b = splitCost (min a 6) (min b 6) := by
    unfold splitCost
    exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
  rw [hz a, hz b, hz1 a, hz1 b, hz2, hc, mergeP, hf a, hf b, ← mergeP]
  exact potZ_merge_le_table (by omega) (by omega) (min_le_right _ _) (min_le_right _ _)

/-- The empty block contributes nothing to the potential. -/
theorem log_potZ_zero : Real.log (potZ 0) = 0 := Real.log_one

/-- The potential of a partition with one more block. -/
theorem potPhi_cons (A : Finset (Fin n)) (P : List (Finset (Fin n))) :
    potPhi (A :: P) = Real.log (potZ A.card) + potPhi P := by simp [potPhi]

/-- The potential does not depend on the order of the blocks. -/
theorem iter_potPhi_perm {P P' : List (Finset (Fin n))} (h : P.Perm P') : potPhi P = potPhi P' := by
  unfold potPhi
  rw [(h.map _).sum_eq]

/-- **One step in exponential form.** For `0 ≤ a ≤ 1` the average of `exp (a Φ)` after the step is at most its value
before the step times `1 - a / 29`, even if a failed merge has the additional cost `splitCost |A| |B| / 58`. -/
theorem exp_potPhi_merge_le_add {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    mergeP A.card B.card * Real.exp (a * potPhi ((A ∪ B) :: R)) +
      (1 - mergeP A.card B.card) *
        Real.exp (a * (potPhi (keepGateP e A B R) + splitCost A.card B.card / 58)) ≤
      (1 - a / 29) * Real.exp (a * potPhi (A :: B :: R)) := by
  have hA : 1 ≤ A.card := Finset.card_pos.2 ⟨_, h₁⟩
  have hB : 1 ≤ B.card := Finset.card_pos.2 ⟨_, h₂⟩
  have hAB : Disjoint A B := (List.pairwise_cons.1 hP.1).1 B (by simp)
  obtain ⟨hc, hc'⟩ := mergeP_mem A.card B.card
  have key := potZ_merge_le hA hB
  have pos := potZ_pos
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (potZ (A.card + B.card)) - Real.log (potZ A.card) - Real.log (potZ B.card) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = splitCost A.card B.card / 58 + Real.log (potZ (A.card - 1)) + Real.log (potZ 2) +
    Real.log (potZ (B.card - 1)) - Real.log (potZ A.card) - Real.log (potZ B.card) := ⟨_, rfl⟩
  have e1 : potPhi ((A ∪ B) :: R) = potPhi (A :: B :: R) + x := by
    simp only [potPhi_cons, Finset.card_union_of_disjoint hAB, hx]
    ring
  have e2 : potPhi (keepGateP e A B R) + splitCost A.card B.card / 58 = potPhi (A :: B :: R) + y := by
    simp only [keepGateP, potPhi_cons, Finset.card_erase_of_mem h₁, Finset.card_erase_of_mem h₂,
      Finset.card_pair e.2, hy]
    ring
  have ex : Real.exp x * (potZ A.card * potZ B.card) = potZ (A.card + B.card) := by
    rw [hx, Real.exp_sub, Real.exp_sub, Real.exp_log (pos _), Real.exp_log (pos _), Real.exp_log (pos _)]
    have := (pos A.card).ne'
    have := (pos B.card).ne'
    field_simp
  have ey : Real.exp y * (potZ A.card * potZ B.card) =
      Real.exp (splitCost A.card B.card / 58) * (potZ (A.card - 1) * potZ 2 * potZ (B.card - 1)) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (pos _),
      Real.exp_log (pos _), Real.exp_log (pos _), Real.exp_log (pos _), Real.exp_log (pos _)]
    have := (pos A.card).ne'
    have := (pos B.card).ne'
    field_simp
  -- the case `a = 1`
  have h1 : mergeP A.card B.card * Real.exp x + (1 - mergeP A.card B.card) * Real.exp y ≤ 1 - 1 / 29 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (pos A.card) (pos B.card))
    rw [← ex, ← ey] at key
    linarith only [key]
  -- `exp` is convex
  have conv : ∀ w : ℝ, Real.exp (a * w) ≤ 1 + a * (Real.exp w - 1) := fun w => by
    have h := convexOn_exp.2 (Set.mem_univ w) (Set.mem_univ 0) ha (sub_nonneg.2 ha') (add_sub_cancel a 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
    linarith only [h]
  have h2 := mul_le_mul_of_nonneg_left (conv x) hc
  have h3 := mul_le_mul_of_nonneg_left (conv y) (sub_nonneg.2 hc')
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h6 : mergeP A.card B.card * Real.exp (a * x) + (1 - mergeP A.card B.card) * Real.exp (a * y) ≤ 1 - a / 29 := by
    linarith only [h2, h3, h4]
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (a * potPhi (A :: B :: R))).le
  rw [e1, e2, mul_add a, mul_add a, Real.exp_add, Real.exp_add]
  linarith only [h7]

/-- One step in exponential form: for `0 ≤ a ≤ 1` the average of `exp (a Φ)` after the step is at most its value before
the step times `exp (-a / 29)`. -/
theorem exp_potPhi_merge_le {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    mergeP A.card B.card * Real.exp (a * potPhi ((A ∪ B) :: R)) +
      (1 - mergeP A.card B.card) * Real.exp (a * potPhi (keepGateP e A B R)) ≤
      Real.exp (a * potPhi (A :: B :: R) - a / 29) := by
  have h1 : (1 - a / 29) * Real.exp (a * potPhi (A :: B :: R)) ≤ Real.exp (a * potPhi (A :: B :: R) - a / 29) := by
    rw [sub_eq_add_neg (a * _), Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-(a / 29))]
  refine le_trans ?_ ((exp_potPhi_merge_le_add hP h₁ h₂ ha ha').trans h1)
  have hc := (mergeP_mem A.card B.card).2
  have hs := splitCost_nonneg A.card B.card
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sub_nonneg.2 hc))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha

/-! ## Comparison with the number of blocks -/

/-- The potential of a partition is nonnegative. -/
theorem potPhi_nonneg (P : List (Finset (Fin n))) : 0 ≤ potPhi P := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨A, -, rfl⟩ := List.mem_map.1 hx
  exact Real.log_nonneg (one_le_potZ _)

/-- The potential is at least a quarter of the number of blocks. -/
theorem nBlocks_le_potPhi (P : List (Finset (Fin n))) : (nBlocks P : ℝ) / 4 ≤ potPhi P := by
  induction P with
  | nil => simp [nBlocks, potPhi]
  | cons A P ih =>
    rw [nBlocks_cons, potPhi_cons]
    push_cast
    split_ifs with hA
    · linarith only [ih, Real.log_nonneg (one_le_potZ A.card)]
    · have h1 := Real.log_le_log (by norm_num)
        (le_potZ (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA)))
      -- `exp (1/4) ≤ 1.33`
      have h2 : 1 / 4 ≤ Real.log (133 / 100) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith only [ih, h1, h2]

/-- The potential is at most the number of blocks. -/
theorem potPhi_le (P : List (Finset (Fin n))) : potPhi P ≤ nBlocks P := by
  induction P with
  | nil => simp [nBlocks, potPhi]
  | cons A P ih =>
    rw [nBlocks_cons, potPhi_cons]
    push_cast
    split_ifs with hA
    · rw [hA, Finset.card_empty, log_potZ_zero]
      linarith only [ih]
    · have h1 := Real.log_le_log (potZ_pos A.card)
        ((potZ_le A.card).trans (by linarith only [Real.exp_one_gt_d9] : _ ≤ Real.exp 1))
      rw [Real.log_exp] at h1
      linarith only [ih, h1]

/-- The potential of the partition into single sites is at most the number of sites. -/
theorem potPhi_singlesP_le (n : ℕ) : potPhi (singlesP n) ≤ n :=
  (potPhi_le _).trans (by exact_mod_cast (validP_singlesP n).nBlocks_le)

end StrongKDesign

end
