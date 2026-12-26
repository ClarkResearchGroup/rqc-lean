import Designs.TwoCopies.ConflictCounts.BlockCriterionStatement

/-!
# Pathwise conflict counts and charges of the voter model

Deterministic facts about `minConf`, `wallCost` and `minCharge`, the least numbers and costs of conflicts over all
outcomes of the voter model run through a gate list.

## Main results

* `minConf_sub_le`, `wallCost_sub_le`: adding one site to the start set changes the count by at most one.
* `exists_profile`: for an admissible `f` there is one weight `g` with `∑_{0<k<n} 1/g(k) ≤ 2 Σ_f` such that every gate
  list `S` with `wallCost S A ≥ f(min(|A|, n - |A|))` has `min(1, minCharge g S A) ≥ log 2`, in both orientations.
* `matching_le_wallCost`: pairwise disjoint gates of a block that are conflicts at `A` are at most `wallCost S A` many.
* `crossing_le_wallCost`: a block that fires every edge of `G` has wall cost at least the size of every matching of
  `G` between `A` and its complement.
* `boundary_le_wallCost`: if `G` has maximum degree `Δ`, the edge boundary of `A` is at most `Δ · wallCost S A`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n : ℕ}

/-! ## One step of the voter model -/

private def plusSet (e : Edge n) (D : Finset (Fin n)) : Finset (Fin n) := insert e.1.1 (insert e.1.2 D)

private def minusSet (e : Edge n) (D : Finset (Fin n)) : Finset (Fin n) := (D.erase e.1.1).erase e.1.2

private theorem mem_plusSet {e : Edge n} {D : Finset (Fin n)} {y : Fin n} :
    y ∈ plusSet e D ↔ y = e.1.1 ∨ y = e.1.2 ∨ y ∈ D := by simp [plusSet]

private theorem mem_minusSet {e : Edge n} {D : Finset (Fin n)} {y : Fin n} :
    y ∈ minusSet e D ↔ y ≠ e.1.2 ∧ y ≠ e.1.1 ∧ y ∈ D := by simp [minusSet]

private theorem minConf_cons_pos {e : Edge n} {S : List (Edge n)} {D : Finset (Fin n)} (h : IsConflict D e) :
    minConf (e :: S) D = 1 + min (minConf S (plusSet e D)) (minConf S (minusSet e D)) := by
  simp [minConf, h, plusSet, minusSet]

private theorem minConf_cons_neg {e : Edge n} {S : List (Edge n)} {D : Finset (Fin n)} (h : ¬ IsConflict D e) :
    minConf (e :: S) D = minConf S D := by
  simp [minConf, h]

/-- At a conflict each of the two outcomes changes exactly one endpoint. -/
private theorem step_one_site {e : Edge n} {D : Finset (Fin n)} (h : IsConflict D e) :
    (∃ z, (z = e.1.1 ∨ z = e.1.2) ∧ plusSet e D = insert z D ∧ z ∉ D) ∧
      ∃ z, (z = e.1.1 ∨ z = e.1.2) ∧ minusSet e D = D.erase z ∧ z ∈ D := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨⟨e.1.2, Or.inr rfl, ?_, hb⟩, ⟨e.1.1, Or.inl rfl, ?_, ha⟩⟩
    · rw [plusSet, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)]
    · rw [minusSet, Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h))]
  · refine ⟨⟨e.1.1, Or.inl rfl, ?_, ha⟩, ⟨e.1.2, Or.inr rfl, ?_, hb⟩⟩
    · rw [plusSet, Finset.insert_eq_of_mem hb]
    · rw [minusSet, Finset.erase_eq_of_notMem ha]

/-! ## The count is Lipschitz in the start set -/

private def diffSet (A B : Finset (Fin n)) : Finset (Fin n) := Finset.univ.filter fun y => ¬ (y ∈ A ↔ y ∈ B)

private theorem mem_diffSet {A B : Finset (Fin n)} {y : Fin n} : y ∈ diffSet A B ↔ ¬ (y ∈ A ↔ y ∈ B) := by
  simp [diffSet]

private theorem minConf_le_add_diff (S : List (Edge n)) (A B : Finset (Fin n)) :
    minConf S B ≤ minConf S A + (diffSet A B).card := by
  induction S generalizing A B with
  | nil => simp [minConf]
  | cons e S ih =>
    by_cases hA : IsConflict A e <;> by_cases hB : IsConflict B e
    · rw [minConf_cons_pos hA, minConf_cons_pos hB]
      have hp : (diffSet (plusSet e A) (plusSet e B)).card ≤ (diffSet A B).card := by
        refine card_le_card fun y hy => ?_
        simp only [mem_diffSet, mem_plusSet] at hy ⊢
        tauto
      have hm : (diffSet (minusSet e A) (minusSet e B)).card ≤ (diffSet A B).card := by
        refine card_le_card fun y hy => ?_
        simp only [mem_diffSet, mem_minusSet] at hy ⊢
        tauto
      have h1 := ih (plusSet e A) (plusSet e B)
      have h2 := ih (minusSet e A) (minusSet e B)
      omega
    · -- only `A` is in conflict: `B` differs from either outcome of `A` in at most one more site
      rw [minConf_cons_pos hA, minConf_cons_neg hB]
      have key : ∀ (A' : Finset (Fin n)) (z : Fin n), (∀ y, y ≠ z → (y ∈ A' ↔ y ∈ A)) →
          minConf S B ≤ minConf S A' + ((diffSet A B).card + 1) := by
        intro A' z hz
        have : (diffSet A' B).card ≤ (diffSet A B).card + 1 := by
          refine (card_le_card (t := insert z (diffSet A B)) fun y hy => ?_).trans (card_insert_le _ _)
          rcases eq_or_ne y z with h | h
          · exact h ▸ mem_insert_self _ _
          · refine mem_insert_of_mem ?_
            rw [mem_diffSet] at hy ⊢
            rwa [hz y h] at hy
        have := ih A' B
        omega
      obtain ⟨⟨z, -, hz, -⟩, ⟨w, -, hw, -⟩⟩ := step_one_site hA
      have h1 := key (plusSet e A) z fun y hy => by rw [hz, mem_insert]; simp [hy]
      have h2 := key (minusSet e A) w fun y hy => by rw [hw, mem_erase]; simp [hy]
      omega
    · -- only `B` is in conflict: `B` takes the value that `A` has on the gate
      rw [minConf_cons_neg hA, minConf_cons_pos hB]
      have key : ∀ (B' : Finset (Fin n)), (∀ y, y ≠ e.1.1 → y ≠ e.1.2 → (y ∈ B' ↔ y ∈ B)) →
          (y1 : e.1.1 ∈ B' ↔ e.1.1 ∈ A) → (y2 : e.1.2 ∈ B' ↔ e.1.2 ∈ A) →
          minConf S B' + 1 ≤ minConf S A + (diffSet A B).card := by
        intro B' hB' y1 y2
        have hsub : diffSet A B' ⊆ diffSet A B := by
          intro y hy
          rw [mem_diffSet] at hy ⊢
          have h1 : y ≠ e.1.1 := fun h => hy (h ▸ y1.symm)
          have h2 : y ≠ e.1.2 := fun h => hy (h ▸ y2.symm)
          rwa [hB' y h1 h2] at hy
        have hne : diffSet A B' ≠ diffSet A B := by
          intro heq
          have : e.1.1 ∈ diffSet A B ∨ e.1.2 ∈ diffSet A B := by
            simp only [mem_diffSet]
            unfold IsConflict at hA hB
            tauto
          rw [← heq] at this
          simp only [mem_diffSet] at this
          tauto
        have := card_lt_card (lt_of_le_of_ne hsub hne)
        have := ih A B'
        omega
      by_cases h1 : e.1.1 ∈ A
      · have h2 : e.1.2 ∈ A := by
          unfold IsConflict at hA; tauto
        have := key (plusSet e B) (fun y h h' => by simp [mem_plusSet, h, h'])
          (by simp [mem_plusSet, h1]) (by simp [mem_plusSet, h2])
        omega
      · have h2 : e.1.2 ∉ A := by
          unfold IsConflict at hA; tauto
        have := key (minusSet e B) (fun y h h' => by simp [mem_minusSet, h, h'])
          (by simp [mem_minusSet, h1]) (by simp [mem_minusSet, h2])
        omega
    · rw [minConf_cons_neg hA, minConf_cons_neg hB]
      exact ih A B

private theorem minConf_le_add_one (S : List (Edge n)) {A B : Finset (Fin n)} (x : Fin n)
    (h : ∀ y, y ≠ x → (y ∈ A ↔ y ∈ B)) : minConf S B ≤ minConf S A + 1 := by
  have hc : (diffSet A B).card ≤ 1 := by
    refine (card_le_card (t := {x}) fun y hy => ?_).trans_eq (card_singleton _)
    rw [mem_diffSet] at hy
    exact mem_singleton.2 (by_contra fun hne => hy (h y hne))
  have := minConf_le_add_diff S A B
  omega

/-- Adding one site to the start set changes the least number of conflicts by at most one. -/
theorem minConf_sub_le (S : List (Edge n)) (A : Finset (Fin n)) (x : Fin n) (_hx : x ∉ A) :
    minConf S (insert x A) ≤ minConf S A + 1 ∧ minConf S A ≤ minConf S (insert x A) + 1 :=
  ⟨minConf_le_add_one S x fun y hy => by simp [hy], minConf_le_add_one S x fun y hy => by simp [hy]⟩

/-- Adding one site to the start set changes the wall cost by at most one. -/
theorem wallCost_sub_le (S : List (Edge n)) (A : Finset (Fin n)) (x : Fin n) (hx : x ∉ A) :
    wallCost S (insert x A) ≤ wallCost S A + 1 ∧ wallCost S A ≤ wallCost S (insert x A) + 1 := by
  have h1 := minConf_sub_le S A x hx
  have h2 := minConf_sub_le S.reverse A x hx
  unfold wallCost
  omega

/-! ## The profile of all blocks that meet `f` -/

private def Meets (f : ℕ → ℝ) (S : List (Edge n)) : Prop :=
  ∀ A : Finset (Fin n), ¬ Absorbed A → f (min A.card (n - A.card)) ≤ wallCost S A

private def costSet (n : ℕ) (f : ℕ → ℝ) (s : ℕ) : Set ℕ :=
  {m | ∃ (S : List (Edge n)) (A : Finset (Fin n)), Meets f S ∧ s ≤ A.card ∧ A.card ≤ n - s ∧ wallCost S A = m}

private theorem not_absorbed_of_card {A : Finset (Fin n)} (h1 : 1 ≤ A.card) (h2 : A.card < n) : ¬ Absorbed A := by
  rintro (rfl | rfl)
  · simp at h1
  · simp at h2

private theorem card_of_not_absorbed {A : Finset (Fin n)} (hA : ¬ Absorbed A) : 1 ≤ A.card ∧ A.card < n := by
  refine ⟨card_pos.2 (nonempty_iff_ne_empty.2 fun h => hA (Or.inl h)), ?_⟩
  have h1 : A.card ≤ n := by simpa using card_le_univ A
  have h2 : A.card ≠ n := fun h => hA (Or.inr (eq_univ_of_card A (by simpa using h)))
  omega

private theorem costSet_nonempty {f : ℕ → ℝ} {S : List (Edge n)} (hS : Meets f S) {s : ℕ} (hs : s ≤ n / 2) :
    (costSet n f s).Nonempty := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := s) (by simp; omega)
  exact ⟨_, S, A, hS, by omega, by omega, rfl⟩

private theorem le_sInf_costSet {f : ℕ → ℝ} (hf : AdmissibleF n f) {S : List (Edge n)} (hS : Meets f S) {s : ℕ}
    (h1 : 1 ≤ s) (hs : s ≤ n / 2) : f s ≤ (sInf (costSet n f s) : ℕ) := by
  obtain ⟨S', A, hS', hl, hu, he⟩ := Nat.sInf_mem (costSet_nonempty hS hs)
  rw [← he]
  exact (hf.2 s _ h1 (by omega) (by omega)).trans (hS' A (not_absorbed_of_card (by omega) (by omega)))

private theorem sInf_costSet_mono {f : ℕ → ℝ} {S : List (Edge n)} (hS : Meets f S) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ n / 2) : sInf (costSet n f s) ≤ sInf (costSet n f t) := by
  obtain ⟨S', A, hS', hl, hu, he⟩ := Nat.sInf_mem (costSet_nonempty hS ht)
  rw [← he]
  exact Nat.sInf_le ⟨S', A, hS', by omega, by omega, rfl⟩

private theorem sInf_costSet_succ {f : ℕ → ℝ} {S : List (Edge n)} (hS : Meets f S) {s : ℕ}
    (hs : s + 1 ≤ n / 2) : sInf (costSet n f (s + 1)) ≤ sInf (costSet n f s) + 1 := by
  obtain ⟨S', A, hS', hl, hu, he⟩ := Nat.sInf_mem (costSet_nonempty (s := s) hS (by omega))
  rw [← he]
  have use : ∀ A' : Finset (Fin n), s + 1 ≤ A'.card → A'.card ≤ n - (s + 1) → wallCost S' A' ≤ wallCost S' A + 1 →
      sInf (costSet n f (s + 1)) ≤ wallCost S' A + 1 := fun A' h1 h2 h3 =>
    (Nat.sInf_le (s := costSet n f (s + 1)) ⟨S', A', hS', h1, h2, rfl⟩).trans h3
  have hAn : A.card ≤ n := by simpa using card_le_univ A
  by_cases h1 : A.card < s + 1
  · obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := univ) (by simp; omega)
    have hc := card_insert_of_notMem hx
    exact use (insert x A) (by omega) (by omega) (wallCost_sub_le S' A x hx).1
  · by_cases h2 : n - (s + 1) < A.card
    · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < A.card by omega)
      have hc := card_erase_of_mem hx
      have h3 := (wallCost_sub_le S' (A.erase x) x (notMem_erase x A)).2
      rw [insert_erase hx] at h3
      exact use (A.erase x) (by omega) (by omega) h3
    · exact use A (by omega) (by omega) (by omega)

/-- If a weight grows by at most one per conflict, the charge is at least the harmonic sum over the conflicts. -/
private theorem sum_inv_le_minCharge (g : ℕ → ℝ) (hg : ∀ k, 1 ≤ k → k < n → 1 ≤ g k)
    (hstep : ∀ D D' : Finset (Fin n), ¬ Absorbed D → ¬ Absorbed D' → D'.card ≤ D.card + 1 →
      D.card ≤ D'.card + 1 → g D'.card ≤ g D.card + 1)
    (S : List (Edge n)) (D : Finset (Fin n)) (a : ℝ) (ha : 0 < a) (hD : ¬ Absorbed D → g D.card ≤ a) :
    ∑ j ∈ range (minConf S D), 1 / (a + j) ≤ minCharge g S D := by
  induction S generalizing D a with
  | nil => simp [minConf, minCharge]
  | cons e S ih =>
    by_cases h : IsConflict D e
    · have hDn : ¬ Absorbed D := by
        rintro (rfl | rfl)
        · simp [IsConflict] at h
        · simp [IsConflict] at h
      have hcard := card_of_not_absorbed hDn
      have hg1 := hg _ hcard.1 hcard.2
      have hga := hD hDn
      have hch : minCharge g (e :: S) D =
          1 / g D.card + min (minCharge g S (plusSet e D)) (minCharge g S (minusSet e D)) := by
        simp [minCharge, h, plusSet, minusSet]
      have key : ∀ D' : Finset (Fin n), D'.card ≤ D.card + 1 → D.card ≤ D'.card + 1 → ∀ m, m ≤ minConf S D' →
          ∑ j ∈ range m, 1 / (a + 1 + j) ≤ minCharge g S D' := by
        intro D' h1 h2 m hm
        refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hm) fun j _ _ => ?_)
          (ih D' (a + 1) (by linarith only [ha]) fun hD' => ?_)
        · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          exact div_nonneg zero_le_one (by linarith only [ha, this])
        · exact (hstep D D' hDn hD' h1 h2).trans (by linarith only [hga])
      obtain ⟨⟨z, -, hz, hzD⟩, ⟨w, -, hw, hwD⟩⟩ := step_one_site h
      have hp : (plusSet e D).card = D.card + 1 := by rw [hz, card_insert_of_notMem hzD]
      have hm : (minusSet e D).card + 1 = D.card := by rw [hw, card_erase_add_one hwD]
      rw [minConf_cons_pos h, hch, add_comm 1, sum_range_succ']
      have hsum : ∀ m : ℕ, ∑ j ∈ range m, 1 / (a + ((j + 1 : ℕ) : ℝ)) = ∑ j ∈ range m, 1 / (a + 1 + j) :=
        fun m => sum_congr rfl fun j _ => by push_cast; ring_nf
      rw [hsum, Nat.cast_zero, add_zero, add_comm]
      refine add_le_add (one_div_le_one_div_of_le (by linarith only [hg1]) hga) (le_min ?_ ?_)
      · exact key _ (by omega) (by omega) _ (min_le_left _ _)
      · exact key _ (by omega) (by omega) _ (min_le_right _ _)
    · have hch : minCharge g (e :: S) D = minCharge g S D := by simp [minCharge, h]
      rw [minConf_cons_neg h, hch]
      exact ih D a ha hD

private theorem log_le_sum_inv (a : ℝ) (ha : 0 < a) (K : ℕ) :
    Real.log (a + K) - Real.log a ≤ ∑ j ∈ range K, 1 / (a + j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h0 : (0 : ℝ) < a + K := by positivity
    have h1 : (0 : ℝ) < a + K + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h1 h0)
    rw [Real.log_div h1.ne' h0.ne'] at h
    have he : (a + K + 1) / (a + K) - 1 = 1 / (a + K) := by field_simp; ring
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith only [h, he, ih]

private theorem sum_fold_le (f : ℕ → ℝ) (hf : AdmissibleF n f) :
    ∑ k ∈ Ico 1 n, 1 / f (min k (n - k)) ≤ 2 * sigmaF n f := by
  have hnn : ∀ s ∈ Icc 1 (n / 2), 0 ≤ 1 / f s := fun s hs => by
    rw [mem_Icc] at hs
    exact div_nonneg zero_le_one (zero_le_one.trans (hf.1 s hs.1 hs.2))
  have half : ∀ (t : Finset ℕ) (φ : ℕ → ℕ), Set.InjOn φ t → (∀ k ∈ t, φ k ∈ Icc 1 (n / 2)) →
      ∑ k ∈ t, 1 / f (φ k) ≤ sigmaF n f := by
    intro t φ hinj hmem
    rw [← sum_image (f := fun s => 1 / f s) hinj]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmem) fun s hs _ => hnn s hs
  rw [← sum_filter_add_sum_filter_not (Ico 1 n) (fun k => k ≤ n / 2), two_mul]
  refine add_le_add (half _ _ ?_ ?_) (half _ _ ?_ ?_)
  · intro x hx y hy h
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx hy
    dsimp only at h
    omega
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    rw [mem_Icc]; omega
  · intro x hx y hy h
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx hy
    dsimp only at h
    omega
  · intro k hk
    simp only [mem_filter, mem_Ico] at hk
    rw [mem_Icc]; omega

/-- One weight `g` for all blocks with wall cost at least `f`: it costs at most `2 Σ_f` and each such block has
truncated charge at least `log 2`. -/
theorem exists_profile (n : ℕ) (_hn : 2 ≤ n) (f : ℕ → ℝ) (hf : AdmissibleF n f) :
    ∃ g : ℕ → ℝ, (∀ k, 1 ≤ k → k < n → 1 ≤ g k) ∧ ∑ k ∈ Finset.Ico 1 n, 1 / g k ≤ 2 * sigmaF n f ∧
      ∀ S : List (Edge n),
        (∀ A : Finset (Fin n), ¬ Absorbed A → f (min A.card (n - A.card)) ≤ wallCost S A) →
        ∀ A : Finset (Fin n), ¬ Absorbed A →
          Real.log 2 ≤ min 1 (minCharge g S A) ∧ Real.log 2 ≤ min 1 (minCharge g S.reverse A) := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hfold : ∀ k, 1 ≤ k → k < n → 1 ≤ f (min k (n - k)) := fun k h1 h2 => hf.1 _ (by omega) (by omega)
  by_cases hex : ∃ S : List (Edge n), Meets f S
  swap
  · exact ⟨fun k => f (min k (n - k)), hfold, sum_fold_le f hf, fun S hS => absurd ⟨S, hS⟩ hex⟩
  obtain ⟨S₀, hS₀⟩ := hex
  set g : ℕ → ℝ := fun k => (sInf (costSet n f (min k (n - k))) : ℕ) with hgdef
  have hfg : ∀ k, 1 ≤ k → k < n → f (min k (n - k)) ≤ g k := fun k h1 h2 =>
    le_sInf_costSet hf hS₀ (by omega) (by omega)
  have hg1 : ∀ k, 1 ≤ k → k < n → 1 ≤ g k := fun k h1 h2 => (hfold k h1 h2).trans (hfg k h1 h2)
  have hstep : ∀ D D' : Finset (Fin n), ¬ Absorbed D → ¬ Absorbed D' → D'.card ≤ D.card + 1 →
      D.card ≤ D'.card + 1 → g D'.card ≤ g D.card + 1 := by
    intro D D' hD hD' h1 h2
    have c := card_of_not_absorbed hD
    have c' := card_of_not_absorbed hD'
    have key : sInf (costSet n f (min D'.card (n - D'.card)))
        ≤ sInf (costSet n f (min D.card (n - D.card))) + 1 := by
      by_cases h : min D'.card (n - D'.card) ≤ min D.card (n - D.card)
      · exact (sInf_costSet_mono hS₀ h (by omega)).trans (Nat.le_succ _)
      · have he : min D'.card (n - D'.card) = min D.card (n - D.card) + 1 := by omega
        rw [he]
        exact sInf_costSet_succ hS₀ (by omega)
    simp only [hgdef]
    exact_mod_cast key
  refine ⟨g, hg1, ?_, fun S hS A hA => ?_⟩
  · refine le_trans (sum_le_sum fun k hk => ?_) (sum_fold_le f hf)
    rw [mem_Ico] at hk
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (hfold k hk.1 hk.2)) (hfg k hk.1 hk.2)
  have c := card_of_not_absorbed hA
  have ha1 := hg1 _ c.1 c.2
  have hmem : sInf (costSet n f (min A.card (n - A.card))) ≤ wallCost S A :=
    Nat.sInf_le ⟨S, A, hS, by omega, by omega, rfl⟩
  have main : ∀ T : List (Edge n), wallCost S A ≤ minConf T A → Real.log 2 ≤ minCharge g T A := by
    intro T hT
    have ha : (0 : ℝ) < g A.card := by linarith only [ha1]
    have hK : g A.card ≤ (minConf T A : ℝ) := by
      simp only [hgdef]
      exact_mod_cast hmem.trans hT
    have h2 : Real.log 2 ≤ Real.log (g A.card + minConf T A) - Real.log (g A.card) := by
      rw [← Real.log_div (by linarith only [ha, hK]) ha.ne']
      refine Real.log_le_log two_pos ?_
      rw [le_div_iff₀ ha]
      linarith only [hK]
    exact h2.trans ((log_le_sum_inv _ ha _).trans
      (sum_inv_le_minCharge g hg1 hstep T A _ ha fun _ => le_rfl))
  exact ⟨le_min hlog (main S (min_le_left _ _)), le_min hlog (main S.reverse (min_le_right _ _))⟩

/-! ## Sweeps of a graph -/

/-- The sites changed along a minimising run cover every gate of the list that is in conflict at the start. -/
private theorem exists_cover (S : List (Edge n)) (D : Finset (Fin n)) :
    ∃ C : Finset (Fin n), C.card ≤ minConf S D ∧ ∀ e ∈ S, IsConflict D e → e.1.1 ∈ C ∨ e.1.2 ∈ C := by
  induction S generalizing D with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons e S ih =>
    by_cases h : IsConflict D e
    · have key : ∀ (D' : Finset (Fin n)) (z : Fin n), (z = e.1.1 ∨ z = e.1.2) → (∀ y, y ≠ z → (y ∈ D' ↔ y ∈ D)) →
          ∃ C : Finset (Fin n), C.card ≤ 1 + minConf S D' ∧
            ∀ e' ∈ e :: S, IsConflict D e' → e'.1.1 ∈ C ∨ e'.1.2 ∈ C := by
        intro D' z hz hD'
        obtain ⟨C, hC, hcov⟩ := ih D'
        refine ⟨insert z C, (card_insert_le _ _).trans (by omega), fun e' he' hc => ?_⟩
        by_cases h1 : e'.1.1 = z
        · exact Or.inl (h1 ▸ mem_insert_self _ _)
        by_cases h2 : e'.1.2 = z
        · exact Or.inr (h2 ▸ mem_insert_self _ _)
        rcases List.mem_cons.1 he' with rfl | he'
        · rcases hz with rfl | rfl
          · exact absurd rfl h1
          · exact absurd rfl h2
        have hc' : IsConflict D' e' := by
          unfold IsConflict at hc ⊢
          rwa [hD' _ h1, hD' _ h2]
        exact (hcov e' he' hc').imp (mem_insert_of_mem) (mem_insert_of_mem)
      obtain ⟨⟨z, hz, hp, -⟩, ⟨w, hw, hm, -⟩⟩ := step_one_site h
      rw [minConf_cons_pos h]
      rcases le_total (minConf S (plusSet e D)) (minConf S (minusSet e D)) with hl | hl
      · rw [min_eq_left hl]
        exact key _ z hz fun y hy => by rw [hp, mem_insert]; simp [hy]
      · rw [min_eq_right hl]
        exact key _ w hw fun y hy => by rw [hm, mem_erase]; simp [hy]
    · obtain ⟨C, hC, hcov⟩ := ih D
      refine ⟨C, by rwa [minConf_cons_neg h], fun e' he' hc => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hc h
      · exact hcov e' he' hc

/-- A block has at least as many conflicts from `A`, in either orientation, as it has pairwise disjoint gates that are
conflicts at `A`. -/
theorem matching_le_wallCost (S : List (Edge n)) (A : Finset (Fin n)) (M : Finset (Edge n))
    (hmem : ∀ e ∈ M, e ∈ S) (hconf : ∀ e ∈ M, IsConflict A e)
    (hdisj : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint ({e.1.1, e.1.2} : Finset (Fin n)) ({e'.1.1, e'.1.2} : Finset (Fin n))) :
    M.card ≤ wallCost S A := by
  have key : ∀ T : List (Edge n), (∀ e ∈ M, e ∈ T) → M.card ≤ minConf T A := by
    intro T hT
    obtain ⟨C, hC, hcov⟩ := exists_cover T A
    have hend : ∀ g : Edge n, (if g.1.1 ∈ C then g.1.1 else g.1.2) ∈ ({g.1.1, g.1.2} : Finset (Fin n)) := by
      intro g
      split_ifs <;> simp
    refine le_trans ?_ hC
    refine card_le_card_of_injOn (fun e : Edge n => if e.1.1 ∈ C then e.1.1 else e.1.2) (fun e he => ?_)
      fun e he e' he' hee => ?_
    · show (if e.1.1 ∈ C then e.1.1 else e.1.2) ∈ C
      split_ifs with hc
      · exact hc
      · exact (hcov e (hT e he) (hconf e he)).resolve_left hc
    · by_contra hne
      dsimp only at hee
      have h' := hend e'
      rw [← hee] at h'
      exact Finset.disjoint_left.1 (hdisj e he e' he' hne) (hend e) h'
  exact le_min (key S hmem) (key S.reverse fun e he => List.mem_reverse.2 (hmem e he))

/-- The changed sites of a block that fires every edge of `G` cover the edge boundary of the start set. -/
private theorem exists_boundary_cover {G : SimpleGraph (Fin n)} {S : List (Edge n)} (h : CoversG G S)
    (A : Finset (Fin n)) : ∃ C : Finset (Fin n), C.card ≤ minConf S A ∧
      ∀ x y, x ∈ A → y ∉ A → G.Adj x y → x ∈ C ∨ y ∈ C := by
  obtain ⟨C, hC, hcov⟩ := exists_cover S A
  refine ⟨C, hC, fun x y hx hy hxy => ?_⟩
  obtain ⟨e, he, hs⟩ := h x y hxy
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hcov e he (Or.inl ⟨h1 ▸ hx, h2 ▸ hy⟩)
    rwa [h1, h2] at this
  · have := hcov e he (Or.inr ⟨h1 ▸ hy, h2 ▸ hx⟩)
    rw [h1, h2] at this
    exact this.symm

private theorem coversG_rev {G : SimpleGraph (Fin n)} {S : List (Edge n)} (h : CoversG G S) :
    CoversG G S.reverse := fun x y hxy => by
  obtain ⟨e, he, hs⟩ := h x y hxy
  exact ⟨e, List.mem_reverse.2 he, hs⟩

/-- A block that fires every edge of `G` has at least as many conflicts from `A` as any matching of `G` between `A`
and its complement has edges. -/
theorem crossing_le_wallCost (G : SimpleGraph (Fin n)) (S : List (Edge n)) (h : CoversG G S) (A : Finset (Fin n))
    (M : Finset (Fin n × Fin n)) (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∉ A ∧ G.Adj x.1 x.2)
    (hdisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2) :
    M.card ≤ minConf S A ∧ M.card ≤ wallCost S A := by
  have key : ∀ T : List (Edge n), CoversG G T → M.card ≤ minConf T A := by
    intro T hT
    obtain ⟨C, hC, hcov⟩ := exists_boundary_cover hT A
    refine le_trans ?_ hC
    refine card_le_card_of_injOn (fun x => if x.1 ∈ C then x.1 else x.2) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨h1, h2, h3⟩ := hM x hx
      show (if x.1 ∈ C then x.1 else x.2) ∈ C
      split_ifs with hc
      · exact hc
      · exact (hcov _ _ h1 h2 h3).resolve_left hc
    · by_contra hne
      have hd := hdisj x hx y hy hne
      have mx := hM x hx
      have my := hM y hy
      dsimp only at hxy
      split_ifs at hxy
      · exact hd.1 hxy
      · exact my.2.1 (hxy ▸ mx.1)
      · exact mx.2.1 (hxy ▸ my.1)
      · exact hd.2 hxy
  exact ⟨key S h, le_min (key S h) (key _ (coversG_rev h))⟩

/-- In a graph of maximum degree `Δ`, the edge boundary of `A` is at most `Δ` times the wall cost of any block that
fires every edge. -/
theorem boundary_le_wallCost (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (S : List (Edge n)) (h : CoversG G S) (A : Finset (Fin n)) (_hA : ¬ Absorbed A) :
    ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card ≤ Δ * wallCost S A := by
  have key : ∀ T : List (Edge n), CoversG G T →
      ((A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2).card ≤ Δ * minConf T A := by
    intro T hT
    obtain ⟨C, hC, hcov⟩ := exists_boundary_cover hT A
    set E := (A ×ˢ Aᶜ).filter fun x => G.Adj x.1 x.2 with hE
    have memE : ∀ x ∈ E, x.1 ∈ A ∧ x.2 ∉ A ∧ G.Adj x.1 x.2 := fun x hx => by
      simpa [hE, and_assoc] using hx
    have hsub : E ⊆ C.biUnion fun z => E.filter fun x => x.1 = z ∨ x.2 = z := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := memE x hx
      rw [mem_biUnion]
      rcases hcov _ _ h1 h2 h3 with hc | hc
      · exact ⟨_, hc, mem_filter.2 ⟨hx, Or.inl rfl⟩⟩
      · exact ⟨_, hc, mem_filter.2 ⟨hx, Or.inr rfl⟩⟩
    have hdeg : ∀ z ∈ C, (E.filter fun x => x.1 = z ∨ x.2 = z).card ≤ Δ := by
      intro z _
      refine le_trans ?_ (hΔ z)
      rw [← G.card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn (fun x => if x.1 = z then x.2 else x.1) (fun x hx => ?_) fun x hx y hy hxy => ?_
      · rw [mem_coe, mem_filter] at hx
        obtain ⟨-, -, h3⟩ := memE x hx.1
        show (if x.1 = z then x.2 else x.1) ∈ G.neighborFinset z
        rw [G.mem_neighborFinset]
        split_ifs with hc
        · exact hc ▸ h3
        · exact hx.2.resolve_left hc ▸ h3.symm
      · rw [mem_coe, mem_filter] at hx hy
        have mx := memE x hx.1
        have my := memE y hy.1
        dsimp only at hxy
        by_cases hz : z ∈ A
        · have hx1 : x.1 = z := hx.2.resolve_right fun h => mx.2.1 (h ▸ hz)
          have hy1 : y.1 = z := hy.2.resolve_right fun h => my.2.1 (h ▸ hz)
          rw [ite_eq_left hx1, ite_eq_left hy1] at hxy
          exact Prod.ext (hx1.trans hy1.symm) hxy
        · have hx1 : x.1 ≠ z := fun h => hz (h ▸ mx.1)
          have hy1 : y.1 ≠ z := fun h => hz (h ▸ my.1)
          rw [ite_eq_right hx1, ite_eq_right hy1] at hxy
          exact Prod.ext hxy ((hx.2.resolve_left hx1).trans (hy.2.resolve_left hy1).symm)
    calc E.card ≤ _ := card_le_card hsub
      _ ≤ C.card * Δ := card_biUnion_le_card_mul _ _ _ hdeg
      _ ≤ Δ * minConf T A := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hC
  rcases min_choice (minConf S A) (minConf S.reverse A) with hm | hm <;> unfold wallCost <;> rw [hm]
  · exact key S h
  · exact key _ (coversG_rev h)

end StrongDesign
