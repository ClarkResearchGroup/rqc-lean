import StrongKDesign.RandomEdge.Matched.CutLower
import StrongKDesign.RelDesign.RandomProof
import StrongKDesign.Tools.BellDefect.DefectStep
import StrongKDesign.Tools.ScaleChain.Classes

/-!
# Relative-error `k`-designs from random edges of a graph: the scales of the edge cuts

For uniformly random edges of a connected graph `G` with `E` edges, this file finds the scales that the iteration of
`StrongKDesign/RelDesign/RandomProof.lean` needs. The scale `l` belongs to the cut level `κ = 2 ^ l c`, `c` the minimum
cut, and `R l` is the number of classes at this level: two sites are in the same class if no cut with fewer than `κ`
edges separates them (`ScaleChain.classes`, also used for `RandomEdgeMatchedLogLog`).

## Main results

* `card_blocks_bd_lt_le`: a partition has at most `|classes G κ|` blocks with fewer than `κ` boundary edges.
* `mul_nBlocks_le_sum_conflictBlocks_reW`: for a partition with `N ≥ 2 |classes G κ|` blocks the average number of
  blocks in conflict with a random edge is at least `κ N / (2 E)`.
* `card_sites_bd_lt_le`: at most `|classes G κ|` sites have degree less than `κ`.
* `lawScales_reW`: if `X` bounds `E / c` and `(E / κ) log |classes G κ|` for all `κ ≥ c`, then the cut levels
  `2 ^ l c`, `l ≤ J`, with `2 ^ J` of the order of `1 + log n`, are scales with the rates `2 ^ l c / (4 E)` and the time
  bound `16 X`.

**Proof idea.** A set with fewer than `κ` boundary edges is a union of classes, and disjoint nonempty unions of classes
are at most as many as the classes. So at least half of `N ≥ 2 |classes G κ|` blocks have `κ` or more boundary edges.
The levels stop at `(1 + log n) c`, because there the rate is large enough to go from `n` blocks to the previous level
in time `E / c`.
-/

noncomputable section

namespace StrongKDesign

open Finset StrongDesign SetChain ScaleChain

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A partition has at most `|classes G κ|` nonempty blocks with fewer than `κ` boundary edges. -/
theorem card_blocks_bd_lt_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {P : List (Finset (Fin n))} (hP : ValidP P)
    (κ : ℕ) : ((P.toFinset.filter fun A => A ≠ ∅).filter fun A => (bd G A).card < κ).card ≤ (classes G κ).card := by
  classical
  have hmem : ∀ A ∈ (P.toFinset.filter fun A => A ≠ ∅).filter fun A => (bd G A).card < κ,
      A ∈ P ∧ A.Nonempty ∧ (bd G A).card < κ := fun A hA => by
    obtain ⟨hA, h⟩ := mem_filter.1 hA
    obtain ⟨hA, hne⟩ := mem_filter.1 hA
    exact ⟨List.mem_toFinset.1 hA, nonempty_iff_ne_empty.2 hne, h⟩
  refine card_le_card_of_injOn (fun A => if h : A.Nonempty then cls G κ h.choose else ∅) (fun A hA => ?_)
    fun A hA B hB hAB => ?_
  · obtain ⟨-, hne, -⟩ := hmem A hA
    simp only [dite_eq_left hne]
    exact cls_mem_classes κ _
  · obtain ⟨hAP, hA, hAκ⟩ := hmem A hA
    obtain ⟨hBP, hB, hBκ⟩ := hmem B hB
    simp only [dite_eq_left hA, dite_eq_left hB] at hAB
    have h1 := cls_subset_of_card_bd_lt hBκ hB.choose_spec
    rw [← hAB] at h1
    exact iter_eq_of_mem hP hAP hBP hA.choose_spec (h1 (self_mem_cls κ _))

/-- At most `|classes G κ|` sites have fewer than `κ` boundary edges. -/
theorem card_sites_bd_lt_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ : ℕ) :
    (univ.filter fun x => (bd G {x}).card < κ).card ≤ (classes G κ).card := by
  classical
  refine card_le_card_of_injOn (cls G κ) (fun x _ => cls_mem_classes κ x) fun x hx y _ hxy => ?_
  have h1 := cls_subset_of_card_bd_lt (mem_filter.1 hx).2 (mem_singleton_self x)
  exact (mem_singleton.1 (h1 (hxy ▸ self_mem_cls κ y))).symm

/-- The cut weight of a set under uniformly random edges, as the sum in `sum_conflictBlocks_eq`. -/
theorem sum_ite_reW (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n)) :
    (∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else reW G e) = ((bd G A).card : ℝ) / reE G := by
  classical
  rw [← cutW_reW_eq_bd, cutW, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h₁ : e.1.1 ∈ A <;> by_cases h₂ : e.1.2 ∈ A <;> simp [IsConflict, h₁, h₂]

/-- For a partition with `N ≥ 2 |classes G κ|` blocks the average number of blocks in conflict with a random edge is at
least `κ N / (2 E)`. -/
theorem mul_nBlocks_le_sum_conflictBlocks_reW {P : List (Finset (Fin n))} (hP : ValidP P) {κ : ℕ}
    (h : 2 * (classes G κ).card ≤ nBlocks P) :
    (κ : ℝ) / (2 * reE G) * nBlocks P ≤ ∑ e, reW G e * (conflictBlocks P e).card := by
  classical
  rw [sum_conflictBlocks_eq, sum_congr rfl fun A _ => sum_ite_reW G A]
  have h1 := card_blocks_bd_lt_le G hP κ
  have h2 := card_filter_add_card_filter_not (s := P.toFinset.filter fun A => A ≠ ∅) (fun A => (bd G A).card < κ)
  rw [hP.card_blocks] at h2
  set S := P.toFinset.filter fun A => A ≠ ∅
  have h3 : (nBlocks P : ℝ) ≤ 2 * ((S.filter fun A => ¬ (bd G A).card < κ).card : ℝ) := by
    exact_mod_cast (by omega : nBlocks P ≤ 2 * (S.filter fun A => ¬ (bd G A).card < κ).card)
  have h4 : ∀ A ∈ S.filter fun A => ¬ (bd G A).card < κ, (κ : ℝ) / reE G ≤ ((bd G A).card : ℝ) / reE G := fun A hA =>
    div_le_div_of_nonneg_right (by exact_mod_cast not_lt.1 (mem_filter.1 hA).2) (Nat.cast_nonneg _)
  have h5 := card_nsmul_le_sum _ _ _ h4
  rw [nsmul_eq_mul] at h5
  have h6 : (0 : ℝ) ≤ κ / (2 * reE G) := by positivity
  calc (κ : ℝ) / (2 * reE G) * nBlocks P
      ≤ κ / (2 * reE G) * (2 * ((S.filter fun A => ¬ (bd G A).card < κ).card : ℝ)) := mul_le_mul_of_nonneg_left h3 h6
    _ = ((S.filter fun A => ¬ (bd G A).card < κ).card : ℝ) * (κ / reE G) := by
        rw [div_mul_eq_div_div_swap]
        ring
    _ ≤ _ := h5
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => by positivity

/-- **The scales of uniformly random edges.** Let `X` bound `E / c` and `(E / κ) log |classes G κ|` for all cut levels
`κ ≥ c`, and let `2 ^ J` lie between `1 + log n` and twice this number. Then the cut levels `2 ^ l c` with `l ≤ J` are
scales with the rates `2 ^ l c / (4 E)` and the time bound `16 X`. -/
theorem lawScales_reW (hn : 2 ≤ n) (hconn : G.Connected) {c : ℕ} (hc1 : 1 ≤ c)
    (hcut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (hcn : c * n ≤ 2 * reE G) {X : ℝ}
    (hX : ∀ κ : ℕ, c ≤ κ → κ ≤ reE G → (reE G : ℝ) / κ * Real.log (classes G κ).card ≤ X)
    (hXc : (reE G : ℝ) / c ≤ X) {J : ℕ} (hJ : 1 + Real.log n ≤ 2 ^ J) (hJ' : (2 : ℝ) ^ J ≤ 2 * (1 + Real.log n)) :
    LawScales (reW G) J (fun l => if l ≤ J then (classes G (2 ^ l * c)).card else n)
      (fun l => ((2 ^ l * c : ℕ) : ℝ) / (4 * reE G)) (16 * X) fun z => ((bd G {z}).card : ℝ) / reE G := by
  classical
  have hE := reE_pos hn hconn
  have hEr : (0 : ℝ) < reE G := by exact_mod_cast hE
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcnr : (c : ℝ) * n ≤ 2 * reE G := by exact_mod_cast hcn
  have hln : 1 + Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnr]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsite : ∀ z : Fin n, c ≤ (bd G {z}).card := fun z => hcut _ (singleton_nonempty z) (singleton_ne_univ z)
  have hpos : ∀ l, (0 : ℝ) < ((2 ^ l * c : ℕ) : ℝ) := fun l => by exact_mod_cast (by positivity : 0 < 2 ^ l * c)
  have hcl : ∀ l, c ≤ 2 ^ l * c := fun l => Nat.le_mul_of_pos_left c (by positivity)
  have hEX : (reE G : ℝ) ≤ X * c := (div_le_iff₀ hcr).1 hXc
  have hX0 : 0 < X := pos_of_mul_pos_left (hEr.trans_le hEX) hcr.le
  have hmono : ∀ l ≤ J, ((2 ^ l * c : ℕ) : ℝ) ≤ 2 ^ J * c := fun l hl => by
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) hcr.le
  have hrate : ∀ l, 16 * X * (((2 ^ l * c : ℕ) : ℝ) / (4 * reE G)) = 4 * (X * ((2 ^ l * c : ℕ) : ℝ) / reE G) :=
    fun l => by ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, reW_nonneg G, sum_reW hE, ?_, ?_, ?_, ?_, ?_⟩
  · -- one class at the level of the minimum cut
    simp only [Nat.zero_le, ite_true, pow_zero, one_mul]
    refine card_eq_one.2 ⟨univ, eq_singleton_iff_unique_mem.2 ⟨?_, fun S hS => ?_⟩⟩
    · exact mem_classes.2 ⟨Classical.arbitrary _, cls_eq_univ hcut _⟩
    · obtain ⟨x, rfl⟩ := mem_classes.1 hS
      exact cls_eq_univ hcut x
  · simp
  · intro l
    split_ifs
    · exact card_pos.2 ⟨_, cls_mem_classes _ (Classical.arbitrary _)⟩
    · omega
  · intro l _
    have := hpos l
    positivity
  · intro l hl
    rw [div_le_one (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (hJ'.trans (mul_le_mul_of_nonneg_left hln two_pos.le)) hcr.le
    linarith [hmono l hl]
  · intro l _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [pow_zero, one_mul]
    exact_mod_cast hcl l
  · intro l hl
    rw [hrate]
    have hK := hpos l
    have h1 : 1 ≤ X * ((2 ^ l * c : ℕ) : ℝ) / reE G := by
      rw [one_le_div hEr]
      exact hEX.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcl l) hX0.le)
    rcases hl.eq_or_lt with rfl | hl
    · -- the last scale
      simp only [Nat.not_succ_le_self, ite_false]
      have h2 : 1 + Real.log n ≤ X * ((2 ^ l * c : ℕ) : ℝ) / reE G := by
        rw [le_div_iff₀ hEr]
        push_cast
        have h3 := mul_le_mul hJ hEX hEr.le (by positivity)
        linarith
      linarith
    · simp only [Nat.succ_le_of_lt hl, ite_true]
      have hcast : ((2 ^ (l + 1) * c : ℕ) : ℝ) = 2 * ((2 ^ l * c : ℕ) : ℝ) := by push_cast; ring
      by_cases hle : 2 ^ (l + 1) * c ≤ reE G
      · have h2 := hX _ (hcl (l + 1)) hle
        rw [hcast, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
        have h3 : Real.log (classes G (2 ^ (l + 1) * c)).card ≤ 2 * (X * ((2 ^ l * c : ℕ) : ℝ) / reE G) := by
          rw [mul_div_assoc', le_div_iff₀ hEr]
          linarith
        linarith
      · have h2 : (reE G : ℝ) < 2 * ((2 ^ l * c : ℕ) : ℝ) := by
          rw [← hcast]
          exact_mod_cast not_le.1 hle
        have h3 : (n : ℝ) ≤ 2 * X := by
          have h4 : (c : ℝ) * n ≤ c * (2 * X) := by linarith
          exact le_of_mul_le_mul_left h4 hcr
        have h4 : X / 2 ≤ X * ((2 ^ l * c : ℕ) : ℝ) / reE G := by
          rw [le_div_iff₀ hEr]
          have := mul_le_mul_of_nonneg_left h2.le hX0.le
          linarith
        have h5 : Real.log (classes G (2 ^ (l + 1) * c)).card ≤ Real.log n := by
          refine Real.log_le_log ?_ ?_
          · exact_mod_cast card_pos.2 ⟨_, cls_mem_classes _ (Classical.arbitrary _)⟩
          · unfold classes
            exact_mod_cast card_image_le.trans_eq (by simp)
        linarith
  · intro l hl P hP h
    simp only [hl, ite_true] at h
    refine le_trans (le_of_eq ?_) (mul_nBlocks_le_sum_conflictBlocks_reW hP h)
    congr 1
    field_simp
    norm_num
  · intro z
    rw [← sum_ite_reW]
    refine sum_le_sum fun e _ => ?_
    have hw0 := reW_nonneg G e
    simp only [mem_singleton]
    split_ifs <;> first | linarith | (exfalso; tauto)
  · intro z
    rw [div_le_one hEr, reE_eq_card_edgeFinset]
    exact_mod_cast card_bd_le G {z}
  · intro z
    rw [pow_zero, one_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) hEr]
    have h1 : (c : ℝ) ≤ (bd G {z}).card := by exact_mod_cast hsite z
    nlinarith only [mul_le_mul_of_nonneg_right h1 hEr.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) (bd G {z}).card) hEr.le]
  · intro l hl
    simp only [Nat.succ_le_of_lt hl, ite_true]
    refine (card_le_card fun z hz => ?_).trans (card_sites_bd_lt_le G (2 ^ (l + 1) * c))
    refine mem_filter.2 ⟨mem_univ z, ?_⟩
    have h1 := (mem_filter.1 hz).2
    rw [mul_div_assoc', div_lt_div_iff₀ hEr (by positivity)] at h1
    have h2 := hpos (l + 1)
    have h3 : ((bd G {z}).card : ℝ) < ((2 ^ (l + 1) * c : ℕ) : ℝ) := by
      by_contra h4
      nlinarith only [h1, mul_le_mul_of_nonneg_right (not_lt.1 h4) hEr.le, mul_pos h2 hEr]
    exact_mod_cast h3

end StrongKDesign

end
