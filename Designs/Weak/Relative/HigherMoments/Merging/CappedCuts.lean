import Designs.Model.GraphWeightStatement
import Designs.Weak.Relative.HigherMoments.Merging.CappedCopies
import Designs.Weak.Relative.HigherMoments.Merging.Count

/-!
# Boundaries of the blocks of a partition

Elementary inequalities between `cutCap k A = min(|A|, |Aᶜ|, log (2k))`, which occurs in the statements, and
`restCap m B P`, the sum of `min(|A|, m)` over the blocks `A ≠ B`, which occurs in the proofs, for `m = capLen q k`.

## Main results

* `capLen q k`: the smallest `m` with `2 k² ≤ q^m`; `capLen_le`: it is at most `5 log (2k)`.
* `min_capLen_le`, `half_le_cutCap`: `min(|A|, m) ≤ 5 cutCap k A` for at most half of the sites, and `cutCap k A ≥ 1/2`.
* **`mul_restCap_le_sum`**: if `h · cutCap k A ≤ f A` for every nonempty proper set, then `h · restCap m B P` is at most
  five times the sum of `f` over the nonempty blocks of `P`, for a largest block `B`.
* `cutW_eq_sum_ite`: the weight of the pairs with exactly one end in `A`, as a sum over all pairs.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The weight of the pairs with exactly one end in `A`, in the form of `IsCutBoundE`. -/
theorem cutW_eq_sum_ite (w : Edge n → ℝ) (A : Finset (Fin n)) :
    cutW w A = ∑ e : Edge n, if (e.1.1 ∈ A ↔ e.1.2 ∈ A) then 0 else w e := by
  unfold cutW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h₁ : e.1.1 ∈ A <;> by_cases h₂ : e.1.2 ∈ A <;> simp [IsConflict, h₁, h₂]

/-- The smallest `m` with `2 k² ≤ q^m`. -/
def capLen (q k : ℕ) : ℕ := Nat.clog q (2 * k ^ 2)

theorem le_pow_capLen (hq : 2 ≤ q) (k : ℕ) : 2 * k ^ 2 ≤ q ^ capLen q k := Nat.le_pow_clog (by omega) _

/-- `capLen q k ≤ 5 log (2k)`. -/
theorem capLen_le (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : (capLen q k : ℝ) ≤ 5 * Real.log (2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 < 2 * k ^ 2 := by nlinarith only [hk]
  have h2 : q ^ (capLen q k - 1) < 2 * k ^ 2 := Nat.pow_pred_clog_lt_self (by omega) h1
  have h3 : 2 ^ (capLen q k - 1) < 2 * k ^ 2 := (Nat.pow_le_pow_left hq _).trans_lt h2
  have h4 : 2 ^ capLen q k ≤ (2 * k) ^ 2 := by
    obtain ⟨m, hm⟩ : ∃ m, capLen q k = m + 1 := by
      rcases h : capLen q k with _ | m
      · rw [h] at h3
        have h5 := le_pow_capLen hq k
        rw [h, pow_zero] at h5
        omega
      · exact ⟨m, rfl⟩
    rw [hm, Nat.add_sub_cancel] at h3
    rw [hm, pow_succ]
    linarith only [h3]
  have h5 : (2 : ℝ) ^ capLen q k ≤ (2 * k) ^ 2 := by exact_mod_cast h4
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  push_cast at h6
  have h7 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (capLen q k))
  have h8 := (log_two_mul_pos hk).le
  linarith only [h6, h7, h8]

/-- For a set with at most half of the sites, `min(|A|, m) ≤ 5 cutCap k A`. -/
theorem min_capLen_le (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin n)} (hA : A.card ≤ Aᶜ.card) :
    ((min A.card (capLen q k) : ℕ) : ℝ) ≤ 5 * cutCap k A := by
  have hA' : (A.card : ℝ) ≤ Aᶜ.card := by exact_mod_cast hA
  have h0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h1 : ((min A.card (capLen q k) : ℕ) : ℝ) ≤ A.card := by exact_mod_cast min_le_left _ _
  have h2 : ((min A.card (capLen q k) : ℕ) : ℝ) ≤ capLen q k := by exact_mod_cast min_le_right _ _
  have h3 := capLen_le hq hk
  unfold cutCap
  rw [min_eq_left hA']
  rcases min_choice (A.card : ℝ) (Real.log (2 * k)) with h | h <;> rw [h]
  · linarith only [h0, h1]
  · linarith only [h2, h3]

/-- The smaller side of a cut has at least one site. -/
theorem one_le_min_card {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    1 ≤ min A.card Aᶜ.card :=
  le_min hA.card_pos
    (Finset.nonempty_iff_ne_empty.2 fun h => hA' (Finset.compl_eq_empty_iff A |>.1 h)).card_pos

/-- `cutCap k A ≥ 1/2` for a nonempty proper set. -/
theorem half_le_cutCap {k : ℕ} (hk : 1 ≤ k) {A : Finset (Fin n)} (hA : A.Nonempty) (hA' : A ≠ Finset.univ) :
    1 / 2 ≤ cutCap k A := by
  have h1 : (1 : ℝ) ≤ min (A.card : ℝ) (Aᶜ.card : ℝ) := by exact_mod_cast one_le_min_card hA hA'
  have h3 := log_two_le_log_two_mul hk
  have h4 := Real.log_two_gt_d9
  exact le_min (by linarith only [h1]) (by linarith only [h3, h4])

/-- A sum over a list of disjoint blocks, of a function that vanishes on the empty block, is the sum over the set of
nonempty blocks. -/
theorem sum_map_eq_sum_blocks {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) {g : Finset (Fin n) → ℝ}
    (hg : g ∅ = 0) : (L.map g).sum = ∑ A ∈ L.toFinset.filter fun A => A ≠ ∅, g A := by
  induction L with
  | nil => simp
  | cons A L ih =>
    obtain ⟨hA, hL'⟩ := List.pairwise_cons.1 hL
    rw [List.map_cons, List.sum_cons, ih hL', List.toFinset_cons, Finset.filter_insert]
    by_cases h : A = ∅
    · rw [ite_eq_right (not_not.2 h), h, hg, zero_add]
    · rw [ite_eq_left h, Finset.sum_insert]
      intro hmem
      have h1 := hA A (List.mem_toFinset.1 (Finset.mem_filter.1 hmem).1)
      exact h (disjoint_self.1 h1)

/-- **The boundaries of the blocks.** If `h · cutCap k A ≤ f A` for every nonempty proper set `A` and `f ≥ 0`, then for
a largest block `B` of `P` the number `restCap (capLen q k) B P`, times `h / 5`, is at most the sum of `f` over the
nonempty blocks of `P`. -/
theorem mul_restCap_le_sum (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) {h : ℝ} (hh : 0 ≤ h) {f : Finset (Fin n) → ℝ}
    (hf0 : ∀ A, 0 ≤ f A) (hf : ∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → h * cutCap k A ≤ f A)
    {P : List (Finset (Fin n))} (hP : ValidP P) {B : Finset (Fin n)} (hB : B ∈ P) (hmax : ∀ A ∈ P, A.card ≤ B.card) :
    h / 5 * restCap (capLen q k) B P ≤ ∑ A ∈ P.toFinset.filter fun A => A ≠ ∅, f A := by
  obtain ⟨hdis, hL⟩ := List.pairwise_cons.1 (hP.perm (List.perm_cons_erase hB)).1
  have h1 : (restCap (capLen q k) B P : ℝ) =
      ∑ A ∈ (P.erase B).toFinset.filter fun A => A ≠ ∅, ((min A.card (capLen q k) : ℕ) : ℝ) := by
    rw [← sum_map_eq_sum_blocks hL (g := fun A => ((min A.card (capLen q k) : ℕ) : ℝ)) (by simp), restCap,
      Nat.cast_list_sum, List.map_map]
    rfl
  have h2 : ∀ A ∈ (P.erase B).toFinset.filter fun A => A ≠ ∅,
      h / 5 * ((min A.card (capLen q k) : ℕ) : ℝ) ≤ f A := by
    intro A hA
    obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
    have hA := List.mem_toFinset.1 hA
    have hd := hdis A hA
    have hne := Finset.nonempty_iff_ne_empty.2 hne
    have hcard := hmax A (List.mem_of_mem_erase hA)
    have hc : A.card ≤ Aᶜ.card := hcard.trans (Finset.card_le_card (Finset.subset_compl_iff_disjoint_right.2 hd))
    have hu : A ≠ Finset.univ := by
      intro hu
      rw [hu, Finset.compl_univ, Finset.card_empty, ← hu] at hc
      exact absurd hne.card_pos (by omega)
    have h3 := mul_le_mul_of_nonneg_left (min_capLen_le hq hk hc) (by linarith only [hh] : 0 ≤ h / 5)
    linarith only [h3, hf A hne hu]
  rw [h1, Finset.mul_sum]
  refine (Finset.sum_le_sum h2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ => hf0 A)
  intro A hA
  obtain ⟨hA, hne⟩ := Finset.mem_filter.1 hA
  exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_of_mem_erase (List.mem_toFinset.1 hA)), hne⟩

end StrongKDesign

end
