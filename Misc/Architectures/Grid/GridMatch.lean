import Architectures.Grid.GridIso
import Misc.Architectures.Grid.GridIso
import Misc.Architectures.Grid.GridStatement

/-!
# Matchings in the boundary of a grid set; `MatchingBound` for grid windows

## Main results

* `StrongDesign.Grid.exists_disjoint_subset`: a finite set of pairs in which each pair meets at most `6` others
  contains pairwise vertex-disjoint pairs numbering at least `1/7` of the set.
* `StrongDesign.Grid.card_nbr_le`: a grid site has at most `4` neighbours.
* `StrongDesign.Grid.exists_matching_bdG`: the boundary pairs `bdG L A` contain a vertex-disjoint subfamily `M`
  with `|bdG L A| ≤ 7 |M|`.
* `StrongDesign.Grid.matchingBound_grid`: every grid window satisfies `MatchingBound (L * L) fGrid`, where
  `fGrid s = max 1 (√s / (7 √2))`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.Grid

/-- The function `f(s) = max(1, √s / (7 √2))` used for grid windows. -/
def fGrid (s : ℕ) : ℝ := max 1 (Real.sqrt s / (7 * Real.sqrt 2))

/-- Greedy matching: pairs of a finite family, each meeting at most `6` others, contain `≥ |P|/7` disjoint pairs. -/
theorem exists_disjoint_subset {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (P : Finset (α × α)), P.card = n →
      (∀ p ∈ P, (P.filter fun p' => p' ≠ p ∧
        ¬ Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}).card ≤ 6) →
      ∃ M ⊆ P, (∀ p ∈ M, ∀ p' ∈ M, p ≠ p' →
          Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}) ∧ P.card ≤ 7 * M.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn h
    rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    set P' := P.filter fun p' => Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2} with hP'
    have hpP' : p ∉ P' := by
      simp only [hP', mem_filter, not_and]
      intro _
      rw [Finset.disjoint_left]
      push Not
      exact ⟨p.1, by simp, by simp⟩
    have hlt : P'.card < n := by
      rw [← hn]
      exact card_lt_card ⟨filter_subset _ _, fun hs => hpP' (hs hp)⟩
    have hsub : P \ P' ⊆ insert p (P.filter fun p' => p' ≠ p ∧
        ¬ Disjoint ({p.1, p.2} : Finset α) {p'.1, p'.2}) := by
      intro p' hp'
      rw [mem_sdiff] at hp'
      simp only [hP', mem_filter, not_and] at hp'
      simp only [mem_insert, mem_filter]
      by_cases he : p' = p
      · exact Or.inl he
      · exact Or.inr ⟨hp'.1, he, hp'.2 hp'.1⟩
    have hcardP : P.card ≤ P'.card + 7 := by
      have h1 : (P \ P').card ≤ 7 := by
        refine (card_le_card hsub).trans ?_
        exact (card_insert_le _ _).trans (by have := h p hp; omega)
      have h2 : P.card ≤ P'.card + (P \ P').card := by
        have h4 := card_sdiff_add_card_inter P P'
        have h3 : (P ∩ P') = P' := inter_eq_right.2 (filter_subset _ _)
        rw [h3] at h4
        omega
      omega
    have hP'h : ∀ p'' ∈ P', (P'.filter fun p' => p' ≠ p'' ∧
        ¬ Disjoint ({p''.1, p''.2} : Finset α) {p'.1, p'.2}).card ≤ 6 := by
      intro p'' hp''
      refine le_trans (card_le_card ?_) (h p'' (filter_subset _ _ hp''))
      exact filter_subset_filter _ (filter_subset _ _)
    obtain ⟨M', hM'P', hM'd, hM'c⟩ := ih _ hlt P' rfl hP'h
    have hpM' : p ∉ M' := fun hm => hpP' (hM'P' hm)
    refine ⟨insert p M', ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hp
      · exact filter_subset _ _ (hM'P' hx)
    · intro a ha b hb hab
      rcases mem_insert.1 ha with h1 | h1
      · rcases mem_insert.1 hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hab
        · rw [h1]; exact (mem_filter.1 (hM'P' h2)).2
      · rcases mem_insert.1 hb with h2 | h2
        · rw [h2]; exact ((mem_filter.1 (hM'P' h1)).2).symm
        · exact hM'd a h1 b h2 hab
    · rw [card_insert_of_notMem hpM']
      omega

/-- The neighbours of a grid site lie among `x - 1, x + 1, x - L, x + L`. -/
theorem val_mem_of_gridAdj {L : ℕ} {x y : Fin (L * L)} (h : gridAdj L x y) :
    y.1 = x.1 - 1 ∨ y.1 = x.1 + 1 ∨ y.1 = x.1 - L ∨ y.1 = x.1 + L := by
  have hx := Nat.div_add_mod x.1 L
  have hy := Nat.div_add_mod y.1 L
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · rw [← h1] at hy; omega
  · rw [← h1] at hy; omega
  · have : L * (y.1 / L) = L * (x.1 / L) + L := by rw [← h2]; ring
    omega
  · have : L * (x.1 / L) = L * (y.1 / L) + L := by rw [← h2]; ring
    omega

theorem card_nbr_le {L : ℕ} (x : Fin (L * L)) : (univ.filter fun y => gridAdj L x y).card ≤ 4 := by
  have h : (univ.filter fun y => gridAdj L x y).card ≤
      ({x.1 - 1, x.1 + 1, x.1 - L, x.1 + L} : Finset ℕ).card := by
    refine card_le_card_of_injOn Fin.val (fun y hy => ?_) Fin.val_injective.injOn
    have hy' := val_mem_of_gridAdj (mem_filter.1 (mem_coe.1 hy)).2
    simp only [mem_coe, mem_insert, mem_singleton]
    exact hy'
  exact h.trans card_le_four

theorem bdG_deg {L : ℕ} (A : Finset (Fin (L * L))) :
    ∀ p ∈ bdG L A, ((bdG L A).filter fun p' => p' ≠ p ∧
      ¬ Disjoint ({p.1, p.2} : Finset (Fin (L * L))) {p'.1, p'.2}).card ≤ 6 := by
  rintro ⟨x, y⟩ hp
  simp only [bdG, mem_filter, mem_univ, true_and] at hp
  obtain ⟨hxA, hyA, hxy⟩ := hp
  set T1 := ((univ.filter fun z => gridAdj L x z).image fun z => (x, z)).erase (x, y) with hT1
  set T2 := ((univ.filter fun z => gridAdj L y z).image fun z => (z, y)).erase (x, y) with hT2
  have c1 : T1.card ≤ 3 := by
    have hm : (x, y) ∈ ((univ.filter fun z => gridAdj L x z).image fun z => (x, z)) :=
      mem_image.2 ⟨y, by simpa using hxy, rfl⟩
    rw [hT1, card_erase_of_mem hm]
    have := card_image_le (s := univ.filter fun z => gridAdj L x z) (f := fun z => (x, z))
    have := card_nbr_le x
    omega
  have c2 : T2.card ≤ 3 := by
    have hm : (x, y) ∈ ((univ.filter fun z => gridAdj L y z).image fun z => (z, y)) :=
      mem_image.2 ⟨x, by simpa using gridAdj_symm hxy, rfl⟩
    rw [hT2, card_erase_of_mem hm]
    have := card_image_le (s := univ.filter fun z => gridAdj L y z) (f := fun z => (z, y))
    have := card_nbr_le y
    omega
  refine le_trans (card_le_card ?_) ((card_union_le T1 T2).trans (by omega))
  rintro ⟨x', y'⟩ hq
  simp only [mem_filter, bdG, mem_univ, true_and] at hq
  obtain ⟨⟨hx'A, hy'A, hxy'⟩, hne, hnd⟩ := hq
  obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.1 hnd
  simp only [mem_insert, mem_singleton] at hv1 hv2
  simp only [mem_union, hT1, hT2, mem_erase, mem_image, mem_filter, mem_univ, true_and]
  rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
  · exact Or.inl ⟨hne, y', hxy', rfl⟩
  · exact absurd hxA hy'A
  · exact absurd hx'A hyA
  · exact Or.inr ⟨hne, x', gridAdj_symm hxy', rfl⟩

theorem exists_matching_bdG {L : ℕ} (A : Finset (Fin (L * L))) :
    ∃ M ⊆ bdG L A, (∀ p ∈ M, ∀ p' ∈ M, p ≠ p' →
        Disjoint ({p.1, p.2} : Finset (Fin (L * L))) {p'.1, p'.2}) ∧ (bdG L A).card ≤ 7 * M.card :=
  exists_disjoint_subset _ _ rfl (bdG_deg A)

theorem matchingBound_grid {L : ℕ} (hL : 2 ≤ L) (B : List (Edge (L * L))) (hB : IsGridWindow L B) :
    MatchingBound (L * L) fGrid B := by
  intro A hA
  have hLL : 2 ≤ L * L := by nlinarith
  have : Nonempty (Edge (L * L)) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  choose! g hgB hgS using hB.2
  have hA0 : A.card ≠ 0 := by
    intro h; exact hA (Or.inl (card_eq_zero.1 h))
  have hA1 : A.card < L * L := by
    have : A ≠ univ := fun h => hA (Or.inr h)
    have := card_lt_card (lt_of_le_of_ne (subset_univ A) this)
    simpa using this
  have hs : 1 ≤ min A.card (L * L - A.card) := by omega
  have hiso := iso_grid (by omega : 1 ≤ L) A
  obtain ⟨M, hMsub, hMd, hMc⟩ := exists_matching_bdG A
  have hset : ∀ p ∈ bdG L A, ({(g p.1 p.2).1.1, (g p.1 p.2).1.2} : Finset (Fin (L * L))) =
      {p.1, p.2} := by
    intro p hp
    simp only [bdG, mem_filter, mem_univ, true_and] at hp
    have h := hgS p.1 p.2 hp.2.2
    unfold edgeSym at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, pair_comm]
  have hgM : ∀ p ∈ M, g p.1 p.2 ∈ B := by
    intro p hp
    have := (mem_filter.1 (hMsub hp)).2
    exact hgB p.1 p.2 this.2.2
  have hinj : Set.InjOn (fun p : Fin (L * L) × Fin (L * L) => g p.1 p.2) M := by
    intro p hp p' hp' he
    by_contra hne
    have hd := hMd p hp p' hp' hne
    have h1 := hset p (hMsub hp)
    have h2 := hset p' (hMsub hp')
    simp only at he
    rw [← h1, ← h2, he] at hd
    simp at hd
  refine ⟨M.image fun p => g p.1 p.2, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    exact hgM p hp
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have hp' := (mem_filter.1 (hMsub hp)).2
    have h := hgS p.1 p.2 hp'.2.2
    unfold edgeSym at h
    unfold IsConflict
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact ⟨hp'.1, hp'.2.1⟩
    · right; rw [h1, h2]; exact ⟨hp'.2.1, hp'.1⟩
  · intro e he e' he' hee'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    obtain ⟨p', hp', rfl⟩ := mem_image.1 he'
    have hpp : p ≠ p' := fun h => hee' (by rw [h])
    rw [hset p (hMsub hp), hset p' (hMsub hp')]
    exact hMd p hp p' hp' hpp
  · rw [card_image_of_injOn hinj]
    have hbd0 : (0 : ℝ) < (bdG L A).card := by
      refine lt_of_lt_of_le (Real.sqrt_pos.2 ?_) hiso
      have : (1 : ℝ) ≤ ((min A.card (L * L - A.card) : ℕ) : ℝ) := by exact_mod_cast hs
      linarith
    have hbdM : ((bdG L A).card : ℝ) ≤ 7 * M.card := by exact_mod_cast hMc
    unfold fGrid
    refine max_le ?_ ?_
    · have : 1 ≤ M.card := by
        by_contra h
        have h0 : M.card = 0 := by omega
        rw [h0, Nat.cast_zero, mul_zero] at hbdM
        linarith
      exact_mod_cast this
    · have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have : Real.sqrt (((min A.card (L * L - A.card) : ℕ) : ℝ)) / Real.sqrt 2 ≤ (bdG L A).card := by
        rw [← Real.sqrt_div (by positivity)]
        exact hiso
      rw [div_le_iff₀ h2] at this
      nlinarith

end StrongDesign.Grid
