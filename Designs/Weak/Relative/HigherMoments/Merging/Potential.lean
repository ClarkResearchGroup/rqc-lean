import RqcLean.Analysis.ExpLog
import Designs.Weak.Relative.HigherMoments.Merging.Partitions

/-!
# Relative-error `k`-designs: the potential

A partition of the sites changes at random: a gate that joins two blocks either merges them (with probability
`mergeP a b`, where `a` and `b` are the block sizes) or splits its two end sites off as single-site blocks. This file
defines a potential `potPhi` on partitions and proves that it decreases on average by at least `1/250` at every such
step.

Main results:

* `potPsi_drift`: the average decrease in one step;
* `nBlocks_le_potPhi`, `potPhi_le`: the potential is between the number of blocks and `20` times that number;
* `exp_potPhi_merge_le`: the average decrease for `exp (a Φ)` with a small `a ≥ 0`.

Idea: a block of `a` sites contributes `20 (1 - r ^ a)` with `r = 19/20`. With `u = r ^ a` and `v = r ^ b`, a merge of
blocks of sizes `a` and `b` gains `20 (1 - u) (1 - v)`, and a split costs `2 - u / r - v / r`. The average gain is affine
in `u` and in `v`, so it is enough to compare it with `1/250` at the ends of their ranges.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ}

/-- The contribution of a block of `a` sites to the potential: `0` for the empty block, `1` for a single site, and at
most `20`. -/
def potPsi (a : ℕ) : ℝ := ∑ j ∈ Finset.range a, (19 / 20 : ℝ) ^ j

/-- The potential of a partition: the sum of the contributions of its blocks. -/
def potPhi (P : List (Finset (Fin n))) : ℝ := (P.map fun A => potPsi A.card).sum

/-- The contribution of a block in closed form. -/
theorem potPsi_eq (a : ℕ) : potPsi a = 20 * (1 - (19 / 20) ^ a) := by
  rw [potPsi, geom_sum_eq (by norm_num)]
  ring

/-- The empty block contributes nothing. -/
theorem potPsi_zero : potPsi 0 = 0 := by simp [potPsi]

/-- A single site contributes `1`. -/
theorem potPsi_one : potPsi 1 = 1 := by simp [potPsi]

/-- The contribution of a block is nonnegative. -/
theorem potPsi_nonneg (a : ℕ) : 0 ≤ potPsi a := Finset.sum_nonneg fun _ _ => by positivity

/-- The contribution of a block is at most `20`, whatever its size. -/
theorem potPsi_le (a : ℕ) : potPsi a ≤ 20 := by
  have h : (0 : ℝ) ≤ (19 / 20) ^ a := by positivity
  rw [potPsi_eq]
  linarith only [h]

/-- A nonempty block contributes at least `1`. -/
theorem one_le_potPsi {a : ℕ} (ha : 1 ≤ a) : 1 ≤ potPsi a := by
  have h : (19 / 20 : ℝ) ^ a ≤ (19 / 20) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  rw [potPsi_eq]
  linarith only [h]

/-- The weight of a merge is symmetric in the two block sizes. -/
theorem mergeP_comm (a b : ℕ) : mergeP a b = mergeP b a := by rw [mergeP, mergeP, min_comm]

/-- The weight of a merge is a probability. -/
theorem mergeP_mem (a b : ℕ) : 0 ≤ mergeP a b ∧ mergeP a b ≤ 1 := by
  unfold mergeP
  split_ifs <;> norm_num

/-- The drift for a single site against a block of `a` sites. -/
theorem potPsi_drift_one {a : ℕ} (ha : 1 ≤ a) :
    mergeP a 1 * potPsi (a + 1) + (1 - mergeP a 1) * (potPsi (a - 1) + 1 + (potPsi (1 - 1) + 1)) ≤
      potPsi a + potPsi 1 - 1 / 250 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hu : (0 : ℝ) ≤ (19 / 20) ^ a := by positivity
  have hu1 : (19 / 20 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [mergeP, ite_eq_left (min_le_right _ _), Nat.add_sub_cancel, Nat.sub_self, potPsi_zero, potPsi_one, potPsi_eq,
    potPsi_eq, potPsi_eq, pow_succ, pow_succ]
  linarith only [hu, hu1]

/-- The average change of the potential in one step, for blocks of `a` and `b` sites, is at most `-1/250`. -/
theorem potPsi_drift {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    mergeP a b * potPsi (a + b) + (1 - mergeP a b) * (potPsi (a - 1) + 1 + (potPsi (b - 1) + 1)) ≤
      potPsi a + potPsi b - 1 / 250 := by
  rcases hb.eq_or_lt with rfl | hb2
  · exact potPsi_drift_one ha
  rcases ha.eq_or_lt with rfl | ha2
  · have h := potPsi_drift_one hb
    rw [mergeP_comm, Nat.add_comm 1 b]
    linarith only [h]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt ha2)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hb2)
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (19 / 20) ^ a := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (19 / 20) ^ b := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hv0 : 0 ≤ v := by rw [hv]; positivity
    have hu1 : u ≤ 1 := by rw [hu]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hv1 : v ≤ 1 := by rw [hv]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have e1 : potPsi (a + 2) = 20 * (1 - 361 / 400 * u) := by rw [potPsi_eq, pow_add, hu]; ring
    have e2 : potPsi (b + 2) = 20 * (1 - 361 / 400 * v) := by rw [potPsi_eq, pow_add, hv]; ring
    have e3 : potPsi (a + 2 - 1) = 20 * (1 - 19 / 20 * u) := by
      rw [show a + 2 - 1 = a + 1 by omega, potPsi_eq, pow_succ, hu]; ring
    have e4 : potPsi (b + 2 - 1) = 20 * (1 - 19 / 20 * v) := by
      rw [show b + 2 - 1 = b + 1 by omega, potPsi_eq, pow_succ, hv]; ring
    have e5 : potPsi (a + 2 + (b + 2)) = 20 * (1 - 361 / 400 * u * (361 / 400 * v)) := by
      rw [potPsi_eq, show a + 2 + (b + 2) = a + b + 4 by ring, pow_add, pow_add, hu, hv]; ring
    rw [mergeP, ite_eq_right (by omega), e1, e2, e3, e4, e5]
    have h1 := mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hv1)
    have h2 := mul_nonneg hu0 (sub_nonneg.2 hv1)
    have h3 := mul_nonneg hv0 (sub_nonneg.2 hu1)
    have h4 := mul_nonneg hu0 hv0
    linarith only [h1, h2, h3, h4]

/-- The number of blocks of a list with one more block. -/
theorem nBlocks_cons (A : Finset (Fin n)) (P : List (Finset (Fin n))) :
    nBlocks (A :: P) = nBlocks P + if A = ∅ then 0 else 1 := by
  unfold nBlocks
  rw [List.countP_cons]
  by_cases h : A = ∅ <;> simp [h]

/-- The potential is at least the number of blocks. -/
theorem nBlocks_le_potPhi (P : List (Finset (Fin n))) : (nBlocks P : ℝ) ≤ potPhi P := by
  induction P with
  | nil => simp [nBlocks, potPhi]
  | cons A P ih =>
    have e : potPhi (A :: P) = potPsi A.card + potPhi P := by simp [potPhi]
    rw [nBlocks_cons, e]
    push_cast
    split_ifs with hA
    · linarith only [ih, potPsi_nonneg A.card]
    · linarith only [ih, one_le_potPsi (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA))]

/-- The potential is at most `20` times the number of blocks. -/
theorem potPhi_le (P : List (Finset (Fin n))) : potPhi P ≤ 20 * nBlocks P := by
  induction P with
  | nil => simp [nBlocks, potPhi]
  | cons A P ih =>
    have e : potPhi (A :: P) = potPsi A.card + potPhi P := by simp [potPhi]
    rw [nBlocks_cons, e]
    push_cast
    split_ifs with hA
    · rw [hA, Finset.card_empty, potPsi_zero]
      linarith only [ih]
    · linarith only [ih, potPsi_le A.card]

/-- The potential of the partition into single sites is the number of sites. -/
theorem potPhi_singlesP (n : ℕ) : potPhi (singlesP n) = n := by
  unfold potPhi singlesP
  rw [List.map_map, List.map_congr_left (g := fun _ => (1 : ℝ)) fun x _ => by simp [potPsi_one]]
  simp

/-- One step in exponential form: for `0 ≤ a ≤ 1/200000` the average of `exp (a Φ)` after the step is at most its value
before the step times `exp (-a / 500)`. -/
theorem exp_potPhi_merge_le {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (hP : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 200000) :
    mergeP A.card B.card * Real.exp (a * potPhi ((A ∪ B) :: R)) +
      (1 - mergeP A.card B.card) * Real.exp (a * potPhi (splitP e A B R)) ≤
      Real.exp (a * potPhi (A :: B :: R) - a / 500) := by
  have hA : 1 ≤ A.card := Finset.card_pos.2 ⟨_, h₁⟩
  have hB : 1 ≤ B.card := Finset.card_pos.2 ⟨_, h₂⟩
  have hAB : Disjoint A B := (List.pairwise_cons.1 hP.1).1 B (by simp)
  have hc := mergeP_mem A.card B.card
  have hdrift := potPsi_drift hA hB
  obtain ⟨x, hx⟩ : ∃ x, x = potPsi (A.card + B.card) - potPsi A.card - potPsi B.card := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = potPsi (A.card - 1) + 1 - potPsi A.card + (potPsi (B.card - 1) + 1 - potPsi B.card) :=
    ⟨_, rfl⟩
  have e1 : potPhi ((A ∪ B) :: R) = potPhi (A :: B :: R) + x := by
    simp only [potPhi, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hAB, hx]
    ring
  have e2 : potPhi (splitP e A B R) = potPhi (A :: B :: R) + y := by
    simp only [potPhi, splitP, List.map_cons, List.sum_cons, Finset.card_erase_of_mem h₁, Finset.card_erase_of_mem h₂,
      Finset.card_singleton, potPsi_one, hy]
    ring
  have split : ∀ {m : ℕ}, 1 ≤ m → 0 ≤ potPsi (m - 1) + 1 - potPsi m ∧ potPsi (m - 1) + 1 - potPsi m ≤ 1 := by
    intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h0 : (0 : ℝ) ≤ (19 / 20) ^ m := by positivity
    have h1 : (19 / 20 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [Nat.add_sub_cancel, potPsi, potPsi, Finset.sum_range_succ]
    constructor <;> linarith only [h0, h1]
  have hx20 : |x| ≤ 20 := by
    have h0 : (0 : ℝ) ≤ (19 / 20) ^ A.card := by positivity
    have h0' : (0 : ℝ) ≤ (19 / 20) ^ B.card := by positivity
    have h1 : (19 / 20 : ℝ) ^ A.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1' : (19 / 20 : ℝ) ^ B.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ex : x = -(20 * ((1 - (19 / 20) ^ A.card) * (1 - (19 / 20) ^ B.card))) := by
      rw [hx, potPsi_eq, potPsi_eq, potPsi_eq, pow_add]
      ring
    have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1')
    have h3 := (mul_le_of_le_one_right (sub_nonneg.2 h1) (sub_le_self 1 h0')).trans (sub_le_self 1 h0)
    rw [ex, abs_neg, abs_of_nonneg (by linarith only [h2])]
    linarith only [h3]
  have hy20 : |y| ≤ 20 := by
    have h1 := split hA
    have h2 := split hB
    rw [hy, abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have key := Rqc.exp_avg_le_of_avg_le (c := mergeP A.card B.card) (D := 20) (δ := 1 / 250) (a := a) (x := x) (y := y)
    hc.1 hc.2 hx20 hy20 (by norm_num) (by norm_num) (by rw [hx, hy]; linarith only [hdrift]) ha
    (by linarith only [ha'])
  have h5 := mul_le_mul_of_nonneg_left key (Real.exp_pos (a * potPhi (A :: B :: R))).le
  rw [← Real.exp_add] at h5
  rw [e1, e2, mul_add a, mul_add a, Real.exp_add, Real.exp_add,
    show a * potPhi (A :: B :: R) - a / 500 = a * potPhi (A :: B :: R) + -(a * (1 / 250) / 2) by ring]
  linarith only [h5]

end StrongKDesign

end
