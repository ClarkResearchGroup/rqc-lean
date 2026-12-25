import RqcLean.Analysis.ExpLog
import Designs.Weak.Relative.HigherMoments.Merging.Partitions

/-!
# Relative-error `k`-designs: the potential

A partition of the sites changes at random: a gate that joins two blocks either merges them (with probability
`mergeP p₀ b₀ a b`, where `a` and `b` are the block sizes) or splits its two end sites off as single-site blocks. This
file defines a potential `potPhi` on partitions and proves that it decreases on average at every such step, by at
least `p₀ (p₀ / 4) ^ b₀`.

Main results, for `0 < p₀ ≤ 18 / 100` and `3 ≤ b₀`:

* `potPsi_add_le`: merging two nonempty blocks lowers the potential by at least `(p₀ / 4) ^ b₀`;
* `potPsi_drift`: the average decrease in one step;
* `mul_nBlocks_le_potPhi`, `potPhi_le`: the potential is comparable to the number of blocks;
* `exp_potPhi_merge_le`: the average decrease for `exp (a Φ)` with a small `a ≥ 0`.

Idea: a block of size `a` contributes `potPsi a = ∑ j ≤ a, (1 - potH j)`, where `potH` grows by the factor `4 / p₀` per
site from `(p₀ / 4) ^ b₀` at two sites up to the value `1`. Splitting a site off a block of size `b` costs `potH b`,
while a merge gains at least `potH (b + 1)`. For `b < b₀` the gain is `4 / p₀` times the cost, which compensates the
small merge probability `p₀`; for `b ≥ b₀` the merge probability is `59 / 100`, and a comparable gain is enough.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The cost of removing one site from a block of `j` sites: zero for `j ≤ 1`, then growing by the factor `4 / p₀` per
site, starting from `(p₀ / 4) ^ b₀` at `j = 2` and capped at `1`. -/
def potH (p₀ : ℝ) (b₀ j : ℕ) : ℝ := if j ≤ 1 then 0 else min 1 ((p₀ / 4) ^ b₀ * (4 / p₀) ^ (j - 2))

/-- The contribution of a block of `a` sites to the potential. It is `0` for the empty block, `1` for a single site, and
at most `b₀ + 2`. -/
def potPsi (p₀ : ℝ) (b₀ a : ℕ) : ℝ := ∑ j ∈ Finset.range a, (1 - potH p₀ b₀ (j + 1))

/-- The potential of a partition of the `n` sites: the sum of the contributions of its blocks, normalised to be zero for
the partition with one block. -/
def potPhi (p₀ : ℝ) (b₀ : ℕ) (P : List (Finset (Fin n))) : ℝ :=
  (P.map fun A => potPsi p₀ b₀ A.card).sum - potPsi p₀ b₀ n

/-- The empty block contributes nothing. -/
theorem potPsi_zero (p₀ : ℝ) (b₀ : ℕ) : potPsi p₀ b₀ 0 = 0 := by simp [potPsi]

/-- A single site contributes `1`. -/
theorem potPsi_one (p₀ : ℝ) (b₀ : ℕ) : potPsi p₀ b₀ 1 = 1 := by simp [potPsi, potH]

/-- Enlarging a block from `a` to `a + 1` sites adds `1 - potH (a + 1)` to its contribution. -/
theorem potPsi_succ (p₀ : ℝ) (b₀ a : ℕ) : potPsi p₀ b₀ (a + 1) = potPsi p₀ b₀ a + (1 - potH p₀ b₀ (a + 1)) :=
  Finset.sum_range_succ _ _

/-- A single site has cost zero. -/
theorem potH_one (p₀ : ℝ) (b₀ : ℕ) : potH p₀ b₀ 1 = 0 := by simp [potH]

/-- The cost of a block of `j + 2` sites. -/
theorem potH_add_two (p₀ : ℝ) (b₀ j : ℕ) :
    potH p₀ b₀ (j + 2) = min 1 ((p₀ / 4) ^ b₀ * (4 / p₀) ^ j) := by simp [potH]

/-- The cost is at most `1`. -/
theorem potH_le_one (p₀ : ℝ) (b₀ j : ℕ) : potH p₀ b₀ j ≤ 1 := by
  unfold potH
  split_ifs
  · exact zero_le_one
  · exact min_le_left _ _

/-- The sizes of the blocks of a partition add up to the number of sites. -/
theorem potSum_card_eq {P : List (Finset (Fin n))} (hP : ValidP P) : (P.map Finset.card).sum = n := by
  have key : ∀ Q : List (Finset (Fin n)), Q.Pairwise Disjoint →
      (Q.map Finset.card).sum = (Q.foldr (· ∪ ·) ∅).card ∧ ∀ x, x ∈ Q.foldr (· ∪ ·) ∅ ↔ ∃ A ∈ Q, x ∈ A := by
    intro Q
    induction Q with
    | nil => simp
    | cons A Q ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
      obtain ⟨i₁, i₂⟩ := ih h₂
      refine ⟨?_, fun x => by simp [i₂]⟩
      rw [List.map_cons, List.sum_cons, i₁, List.foldr_cons, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨B, hB, hxB⟩ := (i₂ x).1 hx'
      exact Finset.disjoint_left.1 (h₁ B hB) hx hxB
  obtain ⟨h₁, h₂⟩ := key P hP.1
  rw [h₁, Finset.eq_univ_iff_forall.2 fun x => (h₂ x).2 (hP.2 x), Finset.card_univ, Fintype.card_fin]

variable {p₀ : ℝ} (hp : 0 < p₀) (hp' : p₀ ≤ 18 / 100) {b₀ : ℕ} (hb : 3 ≤ b₀)

section Cost
include hp

/-- The cost is nonnegative. -/
theorem potH_nonneg (j : ℕ) : 0 ≤ potH p₀ b₀ j := by
  unfold potH
  split_ifs
  · exact le_rfl
  · positivity

/-- The factor `4 / p₀`, applied `b₀` times, brings the smallest cost `(p₀ / 4) ^ b₀` to `1`. -/
theorem potEta_mul (b₀ : ℕ) : (p₀ / 4) ^ b₀ * (4 / p₀) ^ b₀ = 1 := by
  rw [← mul_pow, div_mul_div_cancel₀ (by norm_num), div_self hp.ne', one_pow]

include hp'

/-- The growth factor of the cost per site is at least `1`. -/
theorem one_le_potRatio : 1 ≤ 4 / p₀ := by
  rw [le_div_iff₀ hp]
  linarith

/-- The cost is monotone in the size of the block. -/
theorem potH_mono : Monotone (potH p₀ b₀) := by
  intro i j hij
  rcases Nat.lt_or_ge i 2 with hi | hi
  · have : potH p₀ b₀ i = 0 := by simp [potH, Nat.le_of_lt_succ hi]
    rw [this]
    exact potH_nonneg hp j
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hij)
    rw [potH_add_two, potH_add_two]
    have h := pow_le_pow_right₀ (one_le_potRatio hp hp') (by omega : i ≤ j)
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

/-- The cost `(p₀ / 4) ^ b₀` of a block of two sites is at most `1`. -/
theorem potEta_le_one (b₀ : ℕ) : (p₀ / 4) ^ b₀ ≤ 1 :=
  pow_le_one₀ (by positivity) (by linarith)

/-- The cost of a block of two sites is `(p₀ / 4) ^ b₀`. -/
theorem potH_two : potH p₀ b₀ 2 = (p₀ / 4) ^ b₀ := by
  have := potH_add_two p₀ b₀ 0
  rw [pow_zero, mul_one, min_eq_right (potEta_le_one hp hp' b₀)] at this
  exact this

/-- The cost is `1` for blocks of at least `b₀ + 2` sites. -/
theorem potH_eq_one {j : ℕ} (hj : b₀ + 2 ≤ j) : potH p₀ b₀ j = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
  rw [potH_add_two, min_eq_left]
  rw [← potEta_mul hp b₀]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_potRatio hp hp') (by omega)) (by positivity)

/-- Below the size `b₀` the cost grows by the factor `4 / p₀` per site. -/
theorem potH_step {b : ℕ} (h2 : 2 ≤ b) (hbb : b < b₀) : 4 * potH p₀ b₀ b ≤ p₀ * potH p₀ b₀ (b + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
  have h1 : (p₀ / 4) ^ b₀ * (4 / p₀) ^ (j + 1) ≤ 1 := by
    rw [← potEta_mul hp b₀]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_potRatio hp hp') (by omega)) (by positivity)
  rw [show j + 2 + 1 = j + 1 + 2 by ring, potH_add_two, potH_add_two, min_eq_right h1]
  calc 4 * min 1 ((p₀ / 4) ^ b₀ * (4 / p₀) ^ j) ≤ 4 * ((p₀ / 4) ^ b₀ * (4 / p₀) ^ j) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ = p₀ * ((p₀ / 4) ^ b₀ * (4 / p₀) ^ (j + 1)) := by
        rw [pow_succ]
        field_simp

/-- The gain of a merge is monotone in the size of either block. -/
theorem potPsi_gain_mono (b : ℕ) :
    Monotone fun a => potPsi p₀ b₀ a + potPsi p₀ b₀ b - potPsi p₀ b₀ (a + b) := by
  refine monotone_nat_of_le_succ fun a => ?_
  have h := potH_mono (b₀ := b₀) hp hp' (show a + 1 ≤ a + b + 1 by omega)
  rw [show a + 1 + b = a + b + 1 by ring, potPsi_succ, potPsi_succ]
  linarith

/-- Merging a nonempty block with a block of `b` sites gains at least `potH (b + 1)`. -/
theorem potH_succ_le_gain {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    potH p₀ b₀ (b + 1) ≤ potPsi p₀ b₀ a + potPsi p₀ b₀ b - potPsi p₀ b₀ (a + b) := by
  refine le_trans (le_of_eq ?_) (potPsi_gain_mono hp hp' b ha)
  change _ = potPsi p₀ b₀ 1 + potPsi p₀ b₀ b - potPsi p₀ b₀ (1 + b)
  rw [potPsi_one, Nat.add_comm 1 b, potPsi_succ]
  ring

/-- If one block has at least `b₀` sites and the other at least two, the gain of a merge is almost `1` or more. -/
theorem one_add_potH_le_gain {a b : ℕ} (ha : 2 ≤ a) (hbb : b₀ ≤ b) :
    potH p₀ b₀ (b + 1) + 1 - (p₀ / 4) ^ b₀ ≤ potPsi p₀ b₀ a + potPsi p₀ b₀ b - potPsi p₀ b₀ (a + b) := by
  refine le_trans (le_of_eq ?_) (potPsi_gain_mono hp hp' b ha)
  have h := potPsi_succ p₀ b₀ 1
  rw [potPsi_one, show 1 + 1 = 2 by rfl, potH_two hp hp'] at h
  simp only [Nat.add_comm 2 b, h]
  rw [show b + 2 = b + 1 + 1 by rfl, potPsi_succ, potPsi_succ, potH_eq_one hp hp' (j := b + 1 + 1) (by omega)]
  ring

end Cost

/-- Splitting one site off a block of `a ≥ 1` sites raises the total contribution by `potH a`. -/
theorem potPsi_pred (p₀ : ℝ) (b₀ : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    potPsi p₀ b₀ (a - 1) + 1 = potPsi p₀ b₀ a + potH p₀ b₀ a := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Nat.add_sub_cancel, potPsi_succ]
  ring

/-- The merge weight is symmetric in the two block sizes. -/
theorem mergeP_comm (p₀ : ℝ) (b₀ a b : ℕ) : mergeP p₀ b₀ a b = mergeP p₀ b₀ b a := by
  rw [mergeP, mergeP, max_comm]

include hp hp' hb

omit hb in
/-- Merging two nonempty blocks lowers the potential by at least `(p₀ / 4) ^ b₀`. -/
theorem potPsi_add_le {a b : ℕ} (ha : 1 ≤ a) (hb' : 1 ≤ b) :
    potPsi p₀ b₀ (a + b) + (p₀ / 4) ^ b₀ ≤ potPsi p₀ b₀ a + potPsi p₀ b₀ b := by
  have h1 := potH_succ_le_gain (b₀ := b₀) hp hp' ha b
  have h2 := potH_mono (b₀ := b₀) hp hp' (show 2 ≤ b + 1 by omega)
  rw [potH_two hp hp'] at h2
  linarith

/-- The average cost of a split is smaller than the average gain of a merge, when `b` is the larger block. -/
theorem potH_drift_aux {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (1 - mergeP p₀ b₀ a b) * (potH p₀ b₀ a + potH p₀ b₀ b) + p₀ * (p₀ / 4) ^ b₀ ≤
      mergeP p₀ b₀ a b * (potPsi p₀ b₀ a + potPsi p₀ b₀ b - potPsi p₀ b₀ (a + b)) := by
  have hη : 0 < (p₀ / 4) ^ b₀ := by positivity
  have hG := potH_succ_le_gain (b₀ := b₀) hp hp' ha b
  have hm := potH_mono (b₀ := b₀) hp hp' hab
  have hs := potH_mono (b₀ := b₀) hp hp' (Nat.le_succ b)
  have h0 := potH_nonneg (b₀ := b₀) hp a
  have h1 := potH_le_one p₀ b₀ b
  have ht := potH_two (b₀ := b₀) hp hp'
  rw [Nat.succ_eq_add_one] at hs
  rw [mergeP, max_eq_right hab]
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · obtain rfl : b = 1 := by omega
    obtain rfl : a = 1 := by omega
    rw [ite_eq_right (by omega), potH_one]
    rw [show 1 + 1 = 2 by rfl, ht] at hG
    have := mul_le_mul_of_nonneg_left hG hp.le
    linarith
  · have hηb := potH_mono (b₀ := b₀) hp hp' hb2
    rw [ht] at hηb
    split_ifs with hbb
    · have hpη := mul_le_mul_of_nonneg_right hp' hη.le
      rcases Nat.lt_or_ge a 2 with ha2 | ha2
      · obtain rfl : a = 1 := by omega
        rw [potH_one]
        linarith
      · have hG2 := one_add_potH_le_gain (b₀ := b₀) hp hp' ha2 hbb
        have hη' : (p₀ / 4) ^ b₀ ≤ 1 / 4 := by
          calc (p₀ / 4) ^ b₀ ≤ (p₀ / 4) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
            _ ≤ 1 / 4 := by linarith
        linarith
    · have hst := potH_step (b₀ := b₀) hp hp' hb2 (by omega)
      have h3 := mul_le_mul_of_nonneg_left hG hp.le
      have h4 : p₀ * (p₀ / 4) ^ b₀ ≤ 1 * potH p₀ b₀ b :=
        mul_le_mul (by linarith) hηb hη.le zero_le_one
      have h5 : 0 ≤ p₀ * (potH p₀ b₀ a + potH p₀ b₀ b) := mul_nonneg hp.le (by linarith)
      linarith

/-- The average change of the potential in one step, for blocks of `a` and `b` sites, is at most
`-p₀ (p₀ / 4) ^ b₀`. -/
theorem potPsi_drift {a b : ℕ} (ha : 1 ≤ a) (hb' : 1 ≤ b) :
    mergeP p₀ b₀ a b * potPsi p₀ b₀ (a + b) +
      (1 - mergeP p₀ b₀ a b) * (potPsi p₀ b₀ (a - 1) + 1 + (potPsi p₀ b₀ (b - 1) + 1)) ≤
      potPsi p₀ b₀ a + potPsi p₀ b₀ b - p₀ * (p₀ / 4) ^ b₀ := by
  rw [potPsi_pred p₀ b₀ ha, potPsi_pred p₀ b₀ hb']
  rcases le_total a b with hab | hab
  · linarith [potH_drift_aux hp hp' hb ha hab]
  · have h := potH_drift_aux hp hp' hb hb' hab
    rw [mergeP_comm, Nat.add_comm b a] at h
    linarith

omit hp hp' hb in
/-- The contribution of a block is nonnegative. -/
theorem potPsi_nonneg (a : ℕ) : 0 ≤ potPsi p₀ b₀ a := by
  exact Finset.sum_nonneg fun _ _ => sub_nonneg.2 (potH_le_one _ _ _)

/-- The contribution of a block is at most `b₀ + 2`, whatever its size. -/
theorem potPsi_le (a : ℕ) : potPsi p₀ b₀ a ≤ b₀ + 2 := by
  have h1 : ∀ a : ℕ, potPsi p₀ b₀ a ≤ a := by
    intro a
    induction a with
    | zero => simp [potPsi_zero]
    | succ a ih =>
      rw [potPsi_succ]
      push_cast
      linarith [potH_nonneg (b₀ := b₀) hp (a + 1)]
  induction a with
  | zero =>
    rw [potPsi_zero]
    positivity
  | succ a ih =>
    rcases Nat.lt_or_ge (a + 1) (b₀ + 2) with h | h
    · exact (h1 _).trans (by exact_mod_cast h.le)
    · rw [potPsi_succ, potH_eq_one hp hp' h]
      linarith

omit hb in
/-- Lower bound for the potential of a list of block sizes. -/
theorem potPsi_sum_ge (L : List ℕ) :
    (p₀ / 4) ^ b₀ * ((L.countP fun a => decide (a ≠ 0) : ℕ) - 1 : ℝ) ≤
      (L.map (potPsi p₀ b₀)).sum - potPsi p₀ b₀ L.sum := by
  have hη : 0 < (p₀ / 4) ^ b₀ := by positivity
  induction L with
  | nil =>
    simp only [List.countP_nil, List.map_nil, List.sum_nil, potPsi_zero, Nat.cast_zero]
    linarith
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [List.countP_cons_of_neg (by simp), potPsi_zero, zero_add, Nat.zero_add]
      exact ih
    · rw [List.countP_cons_of_pos (by simpa using ha.ne')]
      push_cast
      rcases Nat.eq_zero_or_pos L.sum with hL | hL
      · have h0 : ∀ x ∈ L, x = 0 := List.sum_eq_zero_iff.1 hL
        have hc : (L.countP fun a => decide (a ≠ 0)) = 0 := List.countP_eq_zero.2 fun x hx => by simp [h0 x hx]
        have hs : (L.map (potPsi p₀ b₀)).sum = 0 :=
          List.sum_eq_zero fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
            rw [h0 x hx, potPsi_zero]
        rw [hc, hs, hL]
        simp
      · have h := potPsi_add_le (b₀ := b₀) hp hp' ha hL
        linarith

omit hb in
/-- The potential of a partition is at least `(p₀ / 4) ^ b₀` times the number of its blocks minus one. -/
theorem mul_nBlocks_le_potPhi {P : List (Finset (Fin n))} (hP : ValidP P) :
    (p₀ / 4) ^ b₀ * ((nBlocks P : ℝ) - 1) ≤ potPhi p₀ b₀ P := by
  have h := potPsi_sum_ge (b₀ := b₀) hp hp' (P.map Finset.card)
  rw [potSum_card_eq hP, List.map_map, List.countP_map] at h
  have hc : nBlocks P = P.countP ((fun a => decide (a ≠ 0)) ∘ Finset.card) := by
    unfold nBlocks
    congr 1
    funext A
    simp
  rw [hc]
  exact h

/-- Sum form of `potPhi_le`. -/
theorem potPsi_sum_le (P : List (Finset (Fin n))) :
    (P.map fun A => potPsi p₀ b₀ A.card).sum ≤ (b₀ + 2) * nBlocks P := by
  induction P with
  | nil => simp [nBlocks]
  | cons A P ih =>
    rw [List.map_cons, List.sum_cons]
    rcases eq_or_ne A ∅ with rfl | hA
    · have : nBlocks (∅ :: P) = nBlocks P := List.countP_cons_of_neg (by simp)
      rw [this, Finset.card_empty, potPsi_zero, zero_add]
      exact ih
    · have : nBlocks (A :: P) = nBlocks P + 1 := List.countP_cons_of_pos (by simpa using hA)
      rw [this]
      push_cast
      linarith [potPsi_le hp hp' hb A.card]

/-- The potential of a partition is at most `b₀ + 2` times the number of its blocks. -/
theorem potPhi_le (P : List (Finset (Fin n))) :
    potPhi p₀ b₀ P ≤ (b₀ + 2) * nBlocks P := by
  have h1 := potPsi_sum_le hp hp' hb P
  have h2 := potPsi_nonneg (p₀ := p₀) (b₀ := b₀) n
  unfold potPhi
  linarith

/-- One step in exponential form: for small `a ≥ 0` the average of `exp (a Φ)` after the step is at most its value
before the step times `exp (-a p₀ (p₀ / 4) ^ b₀ / 2)`. -/
theorem exp_potPhi_merge_le {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a * (8 * ((b₀ : ℝ) + 2) ^ 2) ≤ p₀ * (p₀ / 4) ^ b₀) :
    mergeP p₀ b₀ A.card B.card * Real.exp (a * potPhi p₀ b₀ ((A ∪ B) :: R)) +
      (1 - mergeP p₀ b₀ A.card B.card) * Real.exp (a * potPhi p₀ b₀ (splitP e A B R)) ≤
      Real.exp (a * potPhi p₀ b₀ (A :: B :: R) - a * (p₀ * (p₀ / 4) ^ b₀) / 2) := by
  have hA : 1 ≤ A.card := Finset.card_pos.2 ⟨_, h₁⟩
  have hB : 1 ≤ B.card := Finset.card_pos.2 ⟨_, h₂⟩
  have hAB : Disjoint A B := (List.pairwise_cons.1 hP.1).1 B (by simp)
  have hc : 0 ≤ mergeP p₀ b₀ A.card B.card ∧ mergeP p₀ b₀ A.card B.card ≤ 1 := by
    unfold mergeP
    split_ifs <;> constructor <;> linarith
  have hdrift := potPsi_drift hp hp' hb hA hB
  have hgain := potPsi_add_le (b₀ := b₀) hp hp' hA hB
  have hη : 0 < (p₀ / 4) ^ b₀ := by positivity
  have hη1 := potEta_le_one hp hp' b₀
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have e1 : potPhi p₀ b₀ ((A ∪ B) :: R) = potPhi p₀ b₀ (A :: B :: R) +
      (potPsi p₀ b₀ (A.card + B.card) - potPsi p₀ b₀ A.card - potPsi p₀ b₀ B.card) := by
    simp only [potPhi, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hAB]
    ring
  have e2 : potPhi p₀ b₀ (splitP e A B R) = potPhi p₀ b₀ (A :: B :: R) +
      (potH p₀ b₀ A.card + potH p₀ b₀ B.card) := by
    have h3 := potPsi_pred p₀ b₀ hA
    have h4 := potPsi_pred p₀ b₀ hB
    simp only [potPhi, splitP, List.map_cons, List.sum_cons, Finset.card_erase_of_mem h₁,
      Finset.card_erase_of_mem h₂, Finset.card_singleton, potPsi_one]
    linarith
  rw [potPsi_pred p₀ b₀ hA, potPsi_pred p₀ b₀ hB] at hdrift
  have key := Rqc.exp_avg_le_of_avg_le (D := 2 * ((b₀ : ℝ) + 2)) (δ := p₀ * (p₀ / 4) ^ b₀) (a := a)
    (x := potPsi p₀ b₀ (A.card + B.card) - potPsi p₀ b₀ A.card - potPsi p₀ b₀ B.card)
    (y := potH p₀ b₀ A.card + potH p₀ b₀ B.card) hc.1 hc.2
    (abs_le.2 ⟨by linarith [potPsi_le hp hp' hb A.card, potPsi_le hp hp' hb B.card,
      potPsi_nonneg (p₀ := p₀) (b₀ := b₀) (A.card + B.card)], by linarith⟩)
    (abs_le.2 ⟨by linarith [potH_nonneg (b₀ := b₀) hp A.card, potH_nonneg (b₀ := b₀) hp B.card],
      by linarith [potH_le_one p₀ b₀ A.card, potH_le_one p₀ b₀ B.card]⟩)
    (by linarith) ((mul_le_mul (by linarith) hη1 hη.le zero_le_one).trans_eq (one_mul 1)) (by linarith) ha (by linarith)
  have h5 := mul_le_mul_of_nonneg_left key (Real.exp_pos (a * potPhi p₀ b₀ (A :: B :: R))).le
  rw [← Real.exp_add, ← sub_eq_add_neg] at h5
  rw [e1, e2, mul_add a, mul_add a (potPhi _ _ _), Real.exp_add, Real.exp_add]
  linarith

end StrongKDesign

end
