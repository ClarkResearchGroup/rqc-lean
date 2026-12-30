import Designs.Weak.Relative.HigherMoments.Merging.CappedCuts
import Designs.Weak.Relative.HigherMoments.Steps.Channel

/-!
# The condition on a run of steps

Consequences of `IsCrossingRun` (`Designs/Model/StepScheduleStatement.lean`), the condition that the selected gates of
a run have total weight at most `1` at every site and at least `max c (h · cutCap k A)` across `A`.

## Main definitions

* `crossWt w J A Q`: the total weight in the run `J` of the gates across `A` with no end in `Q`.
* `crossMin w J A = min_Q (|Q| + crossWt w J A Q)`.

## Main results

* `IsCrossingRun.le_crossMin`: in a crossing run `crossMin w J A ≥ max c (h · cutCap k A)`.
* `IsCrossingRun.transport`: the condition does not depend on the order or the names of the steps.
* `IsCrossingRun.le_one`, `IsCrossingRun.le_two`, `IsCrossingRun.max_half`: `c ≤ 1`, `h ≤ 2`, and `c` can be replaced by
  `max c (h / 2)`.
* `IsCrossingRun.le_siteLoad`: the run has a gate at every site with total weight at least `c`.
* `crossMin_union_le`, `crossMin_erase_le`, `crossMin_insert_le`, `crossMin_keep_le`: the change of `crossMin` when two
  sets are joined, when a site is removed or added, and in a failed merge.
* `crossMin_insert_step_le`: one more step raises `crossMin` by at most the weight of its gates across `A`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n k : ℕ} {ι κ : Type*} {c h : ℝ} {w : ι → Edge n → ℝ} {J : Finset ι}

/-- The total weight in the run `J` of the gates with exactly one end in `A` and no end in `Q`. -/
def crossWt (w : ι → Edge n → ℝ) (J : Finset ι) (A Q : Finset (Fin n)) : ℝ :=
  ∑ i ∈ J, ∑ e with IsConflict A e ∧ e.1.1 ∉ Q ∧ e.1.2 ∉ Q, w i e

/-- The minimum over the sets `Q` of sites of `|Q|` plus the weight of the gates across `A` with no end in `Q`. -/
def crossMin (w : ι → Edge n → ℝ) (J : Finset ι) (A : Finset (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun Q : Finset (Fin n) => (Q.card : ℝ) + crossWt w J A Q

/-- The weight of the gates across `A` with no end in `Q` is nonnegative. -/
theorem crossWt_nonneg (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) (A Q : Finset (Fin n)) : 0 ≤ crossWt w J A Q :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => h0 i e

/-- Every set `Q` gives an upper bound for `crossMin`. -/
theorem crossMin_le (w : ι → Edge n → ℝ) (J : Finset ι) (A Q : Finset (Fin n)) :
    crossMin w J A ≤ Q.card + crossWt w J A Q :=
  Finset.inf'_le _ (Finset.mem_univ Q)

/-- The minimum in `crossMin` is attained. -/
theorem exists_crossMin_eq (w : ι → Edge n → ℝ) (J : Finset ι) (A : Finset (Fin n)) :
    ∃ Q : Finset (Fin n), crossMin w J A = Q.card + crossWt w J A Q := by
  obtain ⟨Q, -, hQ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun Q : Finset (Fin n) => (Q.card : ℝ) + crossWt w J A Q
  exact ⟨Q, hQ⟩

theorem crossMin_nonneg (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) (A : Finset (Fin n)) : 0 ≤ crossMin w J A := by
  obtain ⟨Q, hQ⟩ := exists_crossMin_eq w J A
  rw [hQ]
  exact add_nonneg (Nat.cast_nonneg _) (crossWt_nonneg h0 J A Q)

/-- If every gate across `A` that avoids `Q` is a gate across `A'` that avoids `Q'`, then the weights are ordered. -/
theorem crossWt_mono (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) {A A' Q Q' : Finset (Fin n)}
    (h : ∀ e : Edge n, IsConflict A e → e.1.1 ∉ Q → e.1.2 ∉ Q → IsConflict A' e ∧ e.1.1 ∉ Q' ∧ e.1.2 ∉ Q') :
    crossWt w J A Q ≤ crossWt w J A' Q' := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => h0 i e
  obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 he).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ e, h e h1 h2 h3⟩

/-- No gate leads out of the empty set. -/
theorem crossMin_empty (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) : crossMin w J ∅ = 0 := by
  refine le_antisymm ((crossMin_le w J ∅ ∅).trans_eq ?_) (crossMin_nonneg h0 J ∅)
  unfold crossWt
  simp [IsConflict]

/-- In an empty run `crossMin` is zero. -/
theorem crossMin_empty_run (h0 : ∀ i e, 0 ≤ w i e) (A : Finset (Fin n)) : crossMin w ∅ A = 0 := by
  refine le_antisymm ((crossMin_le w ∅ A ∅).trans_eq ?_) (crossMin_nonneg h0 ∅ A)
  simp [crossWt]

/-- `crossMin` is subadditive under unions. -/
theorem crossMin_union_le (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) (A B : Finset (Fin n)) :
    crossMin w J (A ∪ B) ≤ crossMin w J A + crossMin w J B := by
  obtain ⟨Q, hQ⟩ := exists_crossMin_eq w J A
  obtain ⟨Q', hQ'⟩ := exists_crossMin_eq w J B
  have h1 : ((Q ∪ Q').card : ℝ) ≤ Q.card + Q'.card := by exact_mod_cast Finset.card_union_le Q Q'
  have h2 : crossWt w J (A ∪ B) (Q ∪ Q') ≤ crossWt w J A Q + crossWt w J B Q' := by
    unfold crossWt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h3 := h0 i e
    by_cases hA : IsConflict A e ∧ e.1.1 ∉ Q ∧ e.1.2 ∉ Q
    · rw [ite_eq_left hA]
      split_ifs <;> linarith only [h3]
    by_cases hB : IsConflict B e ∧ e.1.1 ∉ Q' ∧ e.1.2 ∉ Q'
    · rw [ite_eq_left hB]
      split_ifs <;> linarith only [h3]
    rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right, add_zero]
    simp only [IsConflict, Finset.mem_union] at hA hB ⊢
    tauto
  have h3 := crossMin_le w J (A ∪ B) (Q ∪ Q')
  rw [hQ, hQ']
  linarith only [h1, h2, h3]

/-- Every set `A'` that differs from `A` at most at the site `u` has `crossMin w J A' ≤ crossMin w J A + 1`: the site
`u` is added to `Q`. -/
theorem crossMin_le_add_one (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) {A A' : Finset (Fin n)} (u : Fin n)
    (h : ∀ x, x ≠ u → (x ∈ A' ↔ x ∈ A)) : crossMin w J A' ≤ crossMin w J A + 1 := by
  obtain ⟨Q, hQ⟩ := exists_crossMin_eq w J A
  have h1 : ((insert u Q).card : ℝ) ≤ Q.card + 1 := by exact_mod_cast Finset.card_insert_le u Q
  have h2 : crossWt w J A' (insert u Q) ≤ crossWt w J A Q := by
    refine crossWt_mono h0 J fun e he h1 h2 => ?_
    rw [Finset.mem_insert, not_or] at h1 h2
    unfold IsConflict at he ⊢
    rw [h _ h1.1, h _ h2.1] at he
    exact ⟨he, h1.2, h2.2⟩
  have h3 := crossMin_le w J A' (insert u Q)
  rw [hQ]
  linarith only [h1, h2, h3]

theorem crossMin_erase_le (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) (A : Finset (Fin n)) (u : Fin n) :
    crossMin w J (A.erase u) ≤ crossMin w J A + 1 :=
  crossMin_le_add_one h0 J u fun x hx => by simp [hx]

theorem crossMin_insert_le (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) (A : Finset (Fin n)) (u : Fin n) :
    crossMin w J (insert u A) ≤ crossMin w J A + 1 :=
  crossMin_le_add_one h0 J u fun x hx => by simp [hx]

/-- **A failed merge** raises the sum of `crossMin` over the blocks by at most `2` if one of the two blocks is a single
site, and by at most `4` otherwise. -/
theorem crossMin_keep_le (h0 : ∀ i e, 0 ≤ w i e) (J : Finset ι) {e : Edge n} {A B : Finset (Fin n)} (h₁ : e.1.1 ∈ A)
    (h₂ : e.1.2 ∈ B) :
    crossMin w J (A.erase e.1.1) + crossMin w J {e.1.1, e.1.2} + crossMin w J (B.erase e.1.2) ≤
      crossMin w J A + crossMin w J B + splitCost A.card B.card := by
  have hA := crossMin_erase_le h0 J A e.1.1
  have hB := crossMin_erase_le h0 J B e.1.2
  have hone : ∀ {C : Finset (Fin n)} {z : Fin n}, z ∈ C → C.card ≤ 1 → C = {z} := fun {C z} hz hC =>
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hz) (by rwa [Finset.card_singleton])).symm
  have he0 := crossMin_empty h0 J
  unfold splitCost
  split_ifs with hm
  · rcases min_le_iff.1 hm with hc | hc
    · obtain rfl := hone h₁ hc
      have h3 := crossMin_insert_le h0 J {e.1.1} e.1.2
      rw [Finset.pair_comm] at h3
      rw [Finset.erase_singleton, he0]
      linarith only [h3, hB]
    · obtain rfl := hone h₂ hc
      have h3 := crossMin_insert_le h0 J {e.1.2} e.1.1
      rw [Finset.erase_singleton, he0]
      linarith only [h3, hA]
  · have h3 := crossMin_insert_le h0 J {e.1.2} e.1.1
    have h4 := crossMin_insert_le h0 J ∅ e.1.2
    rw [he0, insert_empty_eq] at h4
    linarith only [h3, h4, hA, hB]

/-- One more step raises the weight of the gates across `A` by the weight of its gates across `A`. -/
theorem crossWt_insert_step [DecidableEq ι] {i : ι} (hi : i ∉ J) (A : Finset (Fin n)) :
    crossWt w (insert i J) A ∅ = crossWt w J A ∅ + ∑ e with IsConflict A e, w i e := by
  unfold crossWt
  rw [Finset.sum_insert hi, add_comm]
  simp

/-- One more step raises `crossMin` by at most the weight of its gates across `A`. -/
theorem crossMin_insert_step_le [DecidableEq ι] (h0 : ∀ i e, 0 ≤ w i e) {i : ι} (hi : i ∉ J) (A : Finset (Fin n)) :
    crossMin w (insert i J) A ≤ crossMin w J A + ∑ e with IsConflict A e, w i e := by
  obtain ⟨Q, hQ⟩ := exists_crossMin_eq w J A
  have h1 := crossMin_le w (insert i J) A Q
  have h2 : crossWt w (insert i J) A Q ≤ crossWt w J A Q + ∑ e with IsConflict A e, w i e := by
    unfold crossWt
    rw [Finset.sum_insert hi, add_comm]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => h0 i e)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ e, (Finset.mem_filter.1 he).2.1⟩
  rw [hQ]
  linarith only [h1, h2]

/-- For every set `Q` the selected gates across `A` have an end in `Q`, with total weight at most `|Q|`, or no end in
`Q`. -/
theorem IsCrossingRun.le_crossMin (hJ : IsCrossingRun k c h w J) {A : Finset (Fin n)} (hA : A.Nonempty)
    (hA' : A ≠ Finset.univ) : max c (h * cutCap k A) ≤ crossMin w J A := by
  classical
  obtain ⟨y, hy, hload, hcut⟩ := hJ A hA hA'
  obtain ⟨Q, hQ⟩ := exists_crossMin_eq w J A
  rw [hQ]
  refine hcut.trans ?_
  have h1 : ∑ i ∈ J, ∑ x ∈ Q, ∑ e with e.1.1 = x ∨ e.1.2 = x, y i e ≤ Q.card := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun x _ => hload x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine le_trans ?_ (add_le_add h1 le_rfl)
  unfold crossWt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : ∑ x ∈ Q, ∑ e with e.1.1 = x ∨ e.1.2 = x, y i e =
      ∑ e, ∑ x ∈ Q, if e.1.1 = x ∨ e.1.2 = x then y i e else 0 := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [h2]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  obtain ⟨h3, h4⟩ := hy i e
  have h5 : 0 ≤ ∑ x ∈ Q, if e.1.1 = x ∨ e.1.2 = x then y i e else 0 := Finset.sum_nonneg fun x _ => by
    split_ifs
    exacts [h3, le_rfl]
  have h6 : ∀ x ∈ Q, (e.1.1 = x ∨ e.1.2 = x) → y i e ≤ ∑ x ∈ Q, if e.1.1 = x ∨ e.1.2 = x then y i e else 0 := by
    intro x hx hex
    refine (ite_eq_left hex).symm.trans_le
      (Finset.single_le_sum (f := fun x => if e.1.1 = x ∨ e.1.2 = x then y i e else 0) (fun z _ => ?_) hx)
    split_ifs
    exacts [h3, le_rfl]
  by_cases hc : IsConflict A e
  · rw [ite_eq_left hc]
    by_cases hq1 : e.1.1 ∈ Q
    · have h7 := h6 _ hq1 (Or.inl rfl)
      split_ifs <;> linarith only [h3, h4, h7]
    by_cases hq2 : e.1.2 ∈ Q
    · have h7 := h6 _ hq2 (Or.inr rfl)
      split_ifs <;> linarith only [h3, h4, h7]
    rw [ite_eq_left ⟨hc, hq1, hq2⟩]
    linarith only [h4, h5]
  · rw [ite_eq_right hc]
    split_ifs <;> linarith only [h3, h4, h5]

/-- **The condition does not depend on the order or the names of the steps**, and more steps can be added. -/
theorem IsCrossingRun.transport (hJ : IsCrossingRun k c h w J) {w' : κ → Edge n → ℝ} (h0 : ∀ i e, 0 ≤ w' i e)
    {J' : Finset κ} (φ : ι → κ) (hφ : Set.InjOn φ J) (hφJ : ∀ i ∈ J, φ i ∈ J') (hw : ∀ i ∈ J, w' (φ i) = w i) :
    IsCrossingRun k c h w' J' := by
  classical
  intro A hA hA'
  obtain ⟨y, hy, hload, hcut⟩ := hJ A hA hA'
  obtain ⟨z, hz⟩ : ∃ z : κ → Edge n → ℝ, z = fun j e => ∑ i ∈ J with φ i = j, y i e := ⟨_, rfl⟩
  have hz1 : ∀ i ∈ J, z (φ i) = y i := fun i hi => by
    rw [hz]
    funext e
    show ∑ i' ∈ J with φ i' = φ i, y i' e = y i e
    refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨hi, rfl⟩) fun i' hi' hne => ?_
    obtain ⟨hi', he⟩ := Finset.mem_filter.1 hi'
    exact absurd (hφ hi' hi he) hne
  have hz2 : ∀ j, (∀ i ∈ J, φ i ≠ j) → ∀ e, z j e = 0 := fun j hj e => by
    rw [hz]
    exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hj i (Finset.mem_filter.1 hi).1)
  have hsum : ∀ (p : Edge n → Prop) [DecidablePred p],
      ∑ j ∈ J', ∑ e with p e, z j e = ∑ i ∈ J, ∑ e with p e, y i e := by
    intro p _
    refine (Finset.sum_of_injOn φ hφ (fun i hi => hφJ i hi) (fun j _ hj => ?_) fun i hi => ?_).symm
    · refine Finset.sum_eq_zero fun e _ => hz2 j (fun i hi he => hj ⟨i, hi, he⟩) e
    · rw [hz1 i hi]
  refine ⟨z, fun j e => ?_, fun x => ?_, ?_⟩
  · by_cases hj : ∃ i ∈ J, φ i = j
    · obtain ⟨i, hi, rfl⟩ := hj
      rw [hz1 i hi, hw i hi]
      exact hy i e
    · rw [hz2 j (fun i hi he => hj ⟨i, hi, he⟩) e]
      exact ⟨le_rfl, h0 j e⟩
  · exact (hsum fun e => e.1.1 = x ∨ e.1.2 = x).trans_le (hload x)
  · exact hcut.trans_eq (hsum (IsConflict A)).symm

/-- A single site is not the set of all sites. -/
theorem singleton_ne_univ_of_two_le (hn : 2 ≤ n) (x : Fin n) : ({x} : Finset (Fin n)) ≠ Finset.univ := fun h => by
  have h1 := congrArg Finset.card h
  rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- For a single site `x` the gates of the run at `x` have parts of total weight at most `1` and at least
`max c (h · cutCap k {x})`. -/
theorem IsCrossingRun.exists_load (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) (x : Fin n) :
    ∃ y : ι → Edge n → ℝ, (∀ i e, 0 ≤ y i e ∧ y i e ≤ w i e) ∧ ∑ i ∈ J, siteLoad (y i) x ≤ 1 ∧
      max c (h * cutCap k {x}) ≤ ∑ i ∈ J, siteLoad (y i) x := by
  obtain ⟨y, hy, hload, hcut⟩ := hJ {x} (Finset.singleton_nonempty x) (singleton_ne_univ_of_two_le hn x)
  refine ⟨y, hy, hload x, hcut.trans (Finset.sum_le_sum fun i _ => ?_)⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => (hy i e).1
  refine Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩
  rcases (Finset.mem_filter.1 he).2 with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact Or.inl (Finset.mem_singleton.1 h1)
  · exact Or.inr (Finset.mem_singleton.1 h1)

/-- `c ≤ 1`, from the gates at a single site. -/
theorem IsCrossingRun.le_one (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) : c ≤ 1 := by
  obtain ⟨y, -, h1, h2⟩ := hJ.exists_load hn ⟨0, by omega⟩
  exact (le_max_left _ _).trans (h2.trans h1)

/-- `h ≤ 2`, from the gates at a single site and `cutCap k A ≥ 1/2`. -/
theorem IsCrossingRun.le_two (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) (hk : 1 ≤ k) (hh : 0 ≤ h) : h ≤ 2 := by
  obtain ⟨y, -, h1, h2⟩ := hJ.exists_load hn ⟨0, by omega⟩
  have h3 := (le_max_right _ _).trans (h2.trans h1)
  have h4 := mul_le_mul_of_nonneg_left
    (half_le_cutCap hk (Finset.singleton_nonempty _) (singleton_ne_univ_of_two_le hn ⟨0, by omega⟩)) hh
  linarith only [h3, h4]

/-- The larger one of `c` and `h / 2` can be used in place of `c`. -/
theorem IsCrossingRun.max_half (hJ : IsCrossingRun k c h w J) (hk : 1 ≤ k) (hh : 0 ≤ h) :
    IsCrossingRun k (max c (h / 2)) h w J := by
  intro A hA hA'
  obtain ⟨y, hy, hload, hcut⟩ := hJ A hA hA'
  refine ⟨y, hy, hload, le_trans (max_le (max_le (le_max_left _ _) (le_max_of_le_right ?_)) (le_max_right _ _)) hcut⟩
  have h1 := mul_le_mul_of_nonneg_left (half_le_cutCap hk hA hA') hh
  linarith only [h1]

/-- The total weight of the gates of the run at every site is at least `c`. -/
theorem IsCrossingRun.le_siteLoad (hJ : IsCrossingRun k c h w J) (hn : 2 ≤ n) (x : Fin n) :
    c ≤ ∑ i ∈ J, siteLoad (w i) x := by
  obtain ⟨y, hy, -, h2⟩ := hJ.exists_load hn x
  exact (le_max_left _ _).trans (h2.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun e _ => (hy i e).2))

end StrongKDesign

end
