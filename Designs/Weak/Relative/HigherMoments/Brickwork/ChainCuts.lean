import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cuts of a chain and the blocks between them

A cut `c` separates the sites `x < c` of a chain from the sites `x ≥ c`. A set `S` of cuts divides the chain into
blocks. Layer `p` of the brickwork has the gates `(i, i + 1)` with `i % 2 = p`; its cells are the blocks of the cut set
`cellCuts p` (pairs of neighbouring sites, and possibly single sites at the ends).

This file has only combinatorics: the spreading of cuts under one more layer, and the deletion of cuts from a set that
is a union of groups of consecutive cuts.

## Main definitions

* `blockAt S x`: the block of the site `x` for the cut set `S`; `blocksOf S`: the list of all blocks;
* `cellCuts p`: the cuts `c` with `c % 2 = p`;
* `spread S`: the cuts at distance `0` or `2` from `S`;
* `zone ℓ i A`: the cuts at distance at most `2 i` from the groups `[ℓ g, ℓ (g + 1))`, `g ∈ A`;
* `trialSite n ℓ m g`: a site inside the group `g`. Its block for the cuts in `zone ℓ i R` is called the trial block of
  `g`; here `R` is a set of groups that are not deleted.

## Main results

* `blockAt_spread`: a block of `spread S` is inside one cell, or every cell of the other layer that meets it is inside a
  block of `S`;
* `exists_alternating`: at least half of the elements of `A` can be chosen so that any two are separated by an element
  that was not chosen;
* `blockAt_zone_sdiff`: after the deletion of groups `D`, every block is a block of the old cut set or is inside the
  trial block of a deleted group;
* `disjoint_trialBlock`: trial blocks of different chosen groups are disjoint;
* `zone_subset_zone_neighbours`, `card_neighbours_le`: a wide zone of `A` is in the narrow zone of the at most `3 |A|`
  neighbours of `A`.
-/

noncomputable section

namespace StrongKDesign

namespace ChainCuts

open Classical in
/-- The block of the site `x`: the sites that no cut in `S` separates from `x`. -/
def blockAt {n : ℕ} (S : Set ℕ) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∀ c ∈ S, (x.1 < c ↔ y.1 < c)

variable {n : ℕ} {S T : Set ℕ} {x y z : Fin n}

theorem mem_blockAt : y ∈ blockAt S x ↔ ∀ c ∈ S, (x.1 < c ↔ y.1 < c) := by
  simp [blockAt]

theorem self_mem_blockAt (S : Set ℕ) (x : Fin n) : x ∈ blockAt S x := mem_blockAt.2 fun _ _ => Iff.rfl

theorem blockAt_eq_of_mem (h : y ∈ blockAt S x) : blockAt S y = blockAt S x := by
  ext z
  rw [mem_blockAt, mem_blockAt]
  rw [mem_blockAt] at h
  exact forall₂_congr fun c hc => by rw [h c hc]

/-- More cuts give smaller blocks. Only the cuts `c < n` matter. -/
theorem blockAt_mono (h : ∀ c ∈ S, c < n → c ∈ T) (x : Fin n) : blockAt T x ⊆ blockAt S x := by
  intro y hy
  rw [mem_blockAt] at hy ⊢
  intro c hc
  by_cases hcn : c < n
  · exact hy c (h c hc hcn)
  · have := x.2
    have := y.2
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- A block for more cuts is inside a given block for fewer cuts, or disjoint from it. -/
theorem blockAt_subset_or_disjoint (h : ∀ c ∈ S, c < n → c ∈ T) (x y : Fin n) :
    blockAt T x ⊆ blockAt S y ∨ Disjoint (blockAt T x) (blockAt S y) := by
  rw [or_iff_not_imp_right, Finset.not_disjoint_iff]
  rintro ⟨z, hz, hz'⟩
  rw [← blockAt_eq_of_mem hz, ← blockAt_eq_of_mem hz']
  exact blockAt_mono h z

theorem blockAt_eq_or_disjoint (S : Set ℕ) (x y : Fin n) :
    blockAt S x = blockAt S y ∨ Disjoint (blockAt S x) (blockAt S y) := by
  rw [or_iff_not_imp_right, Finset.not_disjoint_iff]
  rintro ⟨z, hz, hz'⟩
  rw [← blockAt_eq_of_mem hz, ← blockAt_eq_of_mem hz']

/-- Without cuts there is one block. -/
theorem blockAt_empty (x : Fin n) : blockAt ∅ x = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => mem_blockAt.2 fun _ hc => absurd hc (Set.notMem_empty _)

/-- The blocks of the cut set `S`. -/
def blocksOf (n : ℕ) (S : Set ℕ) : List (Finset (Fin n)) := (Finset.univ.image (blockAt S)).toList

theorem mem_blocksOf {B : Finset (Fin n)} : B ∈ blocksOf n S ↔ ∃ x, blockAt S x = B := by
  simp [blocksOf]

theorem blockAt_mem_blocksOf (S : Set ℕ) (x : Fin n) : blockAt S x ∈ blocksOf n S := mem_blocksOf.2 ⟨x, rfl⟩

theorem nodup_blocksOf (n : ℕ) (S : Set ℕ) : (blocksOf n S).Nodup := Finset.nodup_toList _

theorem pairwise_disjoint_blocksOf (n : ℕ) (S : Set ℕ) : (blocksOf n S).Pairwise Disjoint := by
  refine (nodup_blocksOf n S).imp_of_mem fun {A B} hA hB hne => ?_
  obtain ⟨x, rfl⟩ := mem_blocksOf.1 hA
  obtain ⟨y, rfl⟩ := mem_blocksOf.1 hB
  exact (blockAt_eq_or_disjoint S x y).resolve_left hne

/-! ## Layers -/

/-- The cuts between the gates of layer `p`. -/
def cellCuts (p : ℕ) : Set ℕ := {c | c % 2 = p}

/-- The cuts at distance `0` or `2` from `S`. -/
def spread (S : Set ℕ) : Set ℕ := {c | c ∈ S ∨ c + 2 ∈ S ∨ (2 ≤ c ∧ c - 2 ∈ S)}

theorem subset_spread (S : Set ℕ) : S ⊆ spread S := fun _ h => Or.inl h

/-- **One more layer.** A block for `spread S` is inside one cell of layer `p`, or every cell of the other layer that
meets it is inside the block for `S`. -/
theorem blockAt_spread {p p' : ℕ} (hpp : p + p' = 1) (S : Set ℕ) (x : Fin n) :
    blockAt (spread S ∩ cellCuts p) x ⊆ blockAt (cellCuts p) x ∨
      ∀ y ∈ blockAt (spread S ∩ cellCuts p) x, blockAt (cellCuts p') y ⊆ blockAt (S ∩ cellCuts p) x := by
  rw [or_iff_not_imp_left, Finset.not_subset]
  rintro ⟨w, hw, hw'⟩ y hy z hz
  rw [mem_blockAt] at hw hw' hy hz ⊢
  push Not at hw'
  obtain ⟨c₀, hc₀, hsep⟩ := hw'
  rintro c ⟨hcS, hcp⟩
  have hcp' : c % 2 = p := hcp
  have hc₀' : c₀ % 2 = p := hc₀
  have h1 : ∀ d, d ∈ spread S → d % 2 = p → ((x.1 < d ↔ w.1 < d) ∧ (x.1 < d ↔ y.1 < d)) := fun d hd hdp =>
    ⟨hw d ⟨hd, hdp⟩, hy d ⟨hd, hdp⟩⟩
  have h2 := h1 c (Or.inl hcS) hcp'
  have h3 := h1 (c + 2) (Or.inr (Or.inr ⟨by omega, by rwa [Nat.add_sub_cancel]⟩)) (by omega)
  have h4 : 2 ≤ c → ((x.1 < c - 2 ↔ w.1 < c - 2) ∧ (x.1 < c - 2 ↔ y.1 < c - 2)) := fun hc =>
    h1 (c - 2) (Or.inr (Or.inl (by rwa [Nat.sub_add_cancel hc]))) (by omega)
  have h5 := hz (c + 1) (show (c + 1) % 2 = p' by omega)
  have h6 : 1 ≤ c → (y.1 < c - 1 ↔ z.1 < c - 1) := fun hc => hz (c - 1) (show (c - 1) % 2 = p' by omega)
  by_cases hc2 : 2 ≤ c
  · have h4' := h4 hc2
    have h6' := h6 (by omega)
    omega
  · by_cases hc1 : 1 ≤ c
    · have h6' := h6 hc1
      omega
    · omega

/-! ## Groups of cuts -/

/-- The cuts at distance at most `2 i` from the groups `[ℓ g, ℓ (g + 1))` with `g ∈ A`. -/
def zone (ℓ i : ℕ) (A : Finset ℕ) : Set ℕ := {c | ∃ g ∈ A, ℓ * g ≤ c + 2 * i ∧ c < ℓ * (g + 1) + 2 * i}

variable {ℓ i : ℕ} {A D R : Finset ℕ}

theorem mem_zone {c : ℕ} : c ∈ zone ℓ i A ↔ ∃ g ∈ A, ℓ * g ≤ c + 2 * i ∧ c < ℓ * (g + 1) + 2 * i := Iff.rfl

theorem zone_mono (h : A ⊆ D) : zone ℓ i A ⊆ zone ℓ i D := fun _ ⟨g, hg, h'⟩ => ⟨g, h hg, h'⟩

theorem zone_union : zone ℓ i (A ∪ D) = zone ℓ i A ∪ zone ℓ i D := by
  ext c
  simp only [Set.mem_union, mem_zone, Finset.mem_union, or_and_right, exists_or]

theorem zone_empty : zone ℓ i ∅ = ∅ := by
  ext c
  simp [mem_zone]

theorem spread_zone_subset (ℓ i : ℕ) (A : Finset ℕ) : spread (zone ℓ i A) ⊆ zone ℓ (i + 1) A := by
  rintro c (⟨g, hg, h1, h2⟩ | ⟨g, hg, h1, h2⟩ | ⟨hc, g, hg, h1, h2⟩) <;> exact ⟨g, hg, by omega, by omega⟩

/-- `A` with its left and right neighbours, as far as they start at a cut `< n`. -/
def neighbours (n ℓ : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A ∪ A.image (· + 1) ∪ A.image (· - 1)).filter fun g => ℓ * g < n

theorem card_neighbours_le (n ℓ : ℕ) (A : Finset ℕ) : (neighbours n ℓ A).card ≤ 3 * A.card := by
  refine (Finset.card_filter_le _ _).trans ?_
  have h1 := Finset.card_union_le (A ∪ A.image (· + 1)) (A.image (· - 1))
  have h2 := Finset.card_union_le A (A.image (· + 1))
  have h3 := Finset.card_image_le (s := A) (f := (· + 1))
  have h4 := Finset.card_image_le (s := A) (f := (· - 1))
  omega

theorem lt_of_mem_neighbours {g : ℕ} (hg : g ∈ neighbours n ℓ A) : ℓ * g < n := (Finset.mem_filter.1 hg).2

theorem neighbours_mono (h : A ⊆ D) : neighbours n ℓ A ⊆ neighbours n ℓ D :=
  Finset.filter_subset_filter _ (Finset.union_subset_union (Finset.union_subset_union h (Finset.image_subset_image h))
    (Finset.image_subset_image h))

theorem subset_neighbours (hA : ∀ g ∈ A, ℓ * g < n) : A ⊆ neighbours n ℓ A := fun g hg =>
  Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hg), hA g hg⟩

/-- **A wide zone of `A` is in the narrow zone of the neighbours of `A`.** -/
theorem zone_subset_zone_neighbours (hi : 2 * i ≤ ℓ) (A : Finset ℕ) :
    ∀ c ∈ zone ℓ i A, c < n → c ∈ zone ℓ 0 (neighbours n ℓ A) := by
  rintro c ⟨g, hg, h1, h2⟩ hcn
  have e1 : ℓ * (g + 1) = ℓ * g + ℓ := by ring
  have hmem : ∀ g', g' ∈ A ∪ A.image (· + 1) ∪ A.image (· - 1) → ℓ * g' ≤ c → c < ℓ * (g' + 1) →
      c ∈ zone ℓ 0 (neighbours n ℓ A) := fun g' h h3 h4 =>
    ⟨g', Finset.mem_filter.2 ⟨h, by omega⟩, by omega, by omega⟩
  by_cases hlow : c < ℓ * g
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hlow)
    have e2 : ℓ * (g' + 1) = ℓ * g' + ℓ := by ring
    exact hmem g' (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g' + 1, hg, rfl⟩)) (by omega) hlow
  · by_cases hhigh : c < ℓ * (g + 1)
    · exact hmem g (Finset.mem_union_left _ (Finset.mem_union_left _ hg)) (by omega) hhigh
    · have e2 : ℓ * (g + 1 + 1) = ℓ * (g + 1) + ℓ := by ring
      exact hmem (g + 1) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, rfl⟩)))
        (by omega) (by omega)

/-- **At least half of `A` can be chosen without neighbours.** Any two chosen elements are separated by an element of
`A` that was not chosen. -/
theorem exists_alternating (A : Finset ℕ) : ∃ T ⊆ A, A.card ≤ 2 * T.card ∧
    ∀ g₁ ∈ T, ∀ g₂ ∈ T, g₁ < g₂ → ∃ h ∈ A \ T, g₁ < h ∧ h < g₂ := by
  suffices h : ∃ T ⊆ A, (∀ g₁ ∈ T, ∀ g₂ ∈ T, g₁ < g₂ → ∃ h ∈ A \ T, g₁ < h ∧ h < g₂) ∧
      ((A.card = 2 * T.card ∧ ∀ g ∈ T, ∃ h ∈ A \ T, g < h) ∨ A.card + 1 = 2 * T.card) by
    obtain ⟨T, hT, hsep, h⟩ := h
    exact ⟨T, hT, by omega, hsep⟩
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, Or.inl ⟨by simp, by simp⟩⟩
  | insert a A ha ih =>
    obtain ⟨T, hT, hsep, h⟩ := ih
    have haA : a ∉ A := fun h => lt_irrefl _ (ha a h)
    have haT : a ∉ T := fun h => haA (hT h)
    rcases h with ⟨hcard, hlast⟩ | hcard
    · -- the largest element so far was not chosen: choose `a`
      have hsub : ∀ h ∈ A \ T, h ∈ insert a A \ insert a T := fun h hh => by
        rw [Finset.mem_sdiff] at hh ⊢
        refine ⟨Finset.mem_insert_of_mem hh.1, fun h' => ?_⟩
        rcases Finset.mem_insert.1 h' with rfl | h'
        · exact haA hh.1
        · exact hh.2 h'
      refine ⟨insert a T, Finset.insert_subset_insert _ hT, fun g₁ h₁ g₂ h₂ hlt => ?_, Or.inr ?_⟩
      · rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · rcases Finset.mem_insert.1 h₂ with rfl | h₂
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (hlt.trans (ha g₂ (hT h₂))) (lt_irrefl _)
        · rcases Finset.mem_insert.1 h₂ with rfl | h₂
          · obtain ⟨h, hh, hgh⟩ := hlast g₁ h₁
            exact ⟨h, hsub h hh, hgh, ha h (Finset.mem_sdiff.1 hh).1⟩
          · obtain ⟨h, hh, hgh⟩ := hsep g₁ h₁ g₂ h₂ hlt
            exact ⟨h, hsub h hh, hgh⟩
      · rw [Finset.card_insert_of_notMem haA, Finset.card_insert_of_notMem haT]
        omega
    · -- the largest element so far may have been chosen: do not choose `a`
      have hsub : ∀ h ∈ A \ T, h ∈ insert a A \ T := fun h hh => by
        rw [Finset.mem_sdiff] at hh ⊢
        exact ⟨Finset.mem_insert_of_mem hh.1, hh.2⟩
      refine ⟨T, hT.trans (Finset.subset_insert _ _), fun g₁ h₁ g₂ h₂ hlt => ?_, Or.inl ⟨?_, fun g hg => ?_⟩⟩
      · obtain ⟨h, hh, hgh⟩ := hsep g₁ h₁ g₂ h₂ hlt
        exact ⟨h, hsub h hh, hgh⟩
      · rw [Finset.card_insert_of_notMem haA]
        omega
      · exact ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, haT⟩, ha g (hT hg)⟩

/-! ## Deletion of groups -/

/-- A site of the group `g`: `ℓ g + m`, or the last site of the chain. -/
def trialSite (n ℓ m : ℕ) (hn : 1 ≤ n) (g : ℕ) : Fin n := ⟨min (ℓ * g + m) (n - 1), by omega⟩

variable {m p : ℕ}

/-- **Deletion of the groups `D`.** `R` are groups that are not deleted. A block for the remaining cuts is inside a
block for the old cuts, or inside the block of the trial site of a deleted group for the cuts of `R`. -/
theorem blockAt_zone_sdiff (hn : 1 ≤ n) (hm : 2 * i ≤ m) (hℓ : m + 2 * i + 1 ≤ ℓ) (hR : R ⊆ A \ D) (x : Fin n) :
    blockAt (zone ℓ i (A \ D) ∩ cellCuts p) x ⊆ blockAt (zone ℓ i A ∩ cellCuts p) x ∨
      ∃ g ∈ D ∩ A, blockAt (zone ℓ i (A \ D) ∩ cellCuts p) x ⊆
        blockAt (zone ℓ i R ∩ cellCuts p) (trialSite n ℓ m hn g) := by
  rw [or_iff_not_imp_left, Finset.not_subset]
  rintro ⟨y, hy, hy'⟩
  rw [mem_blockAt] at hy hy'
  push Not at hy'
  obtain ⟨c, ⟨⟨g, hgA, hg1, hg2⟩, hcp⟩, hsep⟩ := hy'
  have hnot : c ∉ zone ℓ i (A \ D) := fun h => by
    have := hy c ⟨h, hcp⟩
    omega
  have hgD : g ∈ D := by
    by_contra h
    exact hnot ⟨g, Finset.mem_sdiff.2 ⟨hgA, h⟩, hg1, hg2⟩
  refine ⟨g, Finset.mem_inter.2 ⟨hgD, hgA⟩, fun z hz => ?_⟩
  rw [mem_blockAt] at hz ⊢
  rintro c' ⟨⟨h, hh, hh1, hh2⟩, hcp'⟩
  have hhA := hR hh
  have hmem : c' ∈ zone ℓ i (A \ D) := ⟨h, hhA, hh1, hh2⟩
  have hyc := hy c' ⟨hmem, hcp'⟩
  have hzc := hz c' ⟨hmem, hcp'⟩
  have hne : ¬ (ℓ * h ≤ c + 2 * i ∧ c < ℓ * (h + 1) + 2 * i) := fun h' => hnot ⟨h, hhA, h'⟩
  have hhg : h ≠ g := by
    rintro rfl
    exact hne ⟨hg1, hg2⟩
  have e1 : ℓ * (g + 1) = ℓ * g + ℓ := by ring
  have e2 : ℓ * (h + 1) = ℓ * h + ℓ := by ring
  have hx := x.2
  have hy2 := y.2
  have ht : (trialSite n ℓ m hn g).1 = min (ℓ * g + m) (n - 1) := rfl
  rcases lt_or_gt_of_ne hhg with hlt | hlt
  · have e3 : ℓ * (h + 1) ≤ ℓ * g := Nat.mul_le_mul_left ℓ hlt
    omega
  · have e3 : ℓ * (g + 1) ≤ ℓ * h := Nat.mul_le_mul_left ℓ hlt
    omega

/-- **The trial blocks of two groups that are separated by a group in `R` are disjoint.** -/
theorem disjoint_trialBlock (hn : 1 ≤ n) (hp : p < 2) (hℓ : m + 2 ≤ ℓ) {g₁ g₂ h : ℕ} (hg₂ : ℓ * g₂ < n) (hh : h ∈ R)
    (h1 : g₁ < h) (h2 : h < g₂) :
    Disjoint (blockAt (zone ℓ i R ∩ cellCuts p) (trialSite n ℓ m hn g₁))
      (blockAt (zone ℓ i R ∩ cellCuts p) (trialSite n ℓ m hn g₂)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [mem_blockAt] at hz hz'
  have e1 : ℓ * (h + 1) = ℓ * h + ℓ := by ring
  have e2 : ℓ * (g₁ + 1) = ℓ * g₁ + ℓ := by ring
  have e3 : ℓ * (g₁ + 1) ≤ ℓ * h := Nat.mul_le_mul_left ℓ h1
  have e4 : ℓ * (h + 1) ≤ ℓ * g₂ := Nat.mul_le_mul_left ℓ h2
  obtain ⟨c, hc1, hc2, hcp⟩ : ∃ c, ℓ * h ≤ c ∧ c < ℓ * h + 2 ∧ c % 2 = p := by
    by_cases h' : (ℓ * h) % 2 = p
    · exact ⟨ℓ * h, le_rfl, by omega, h'⟩
    · exact ⟨ℓ * h + 1, by omega, by omega, by omega⟩
  have hc : c ∈ zone ℓ i R ∩ cellCuts p := ⟨⟨h, hh, by omega, by omega⟩, hcp⟩
  have h3 := hz c hc
  have h4 := hz' c hc
  have ht₁ : (trialSite n ℓ m hn g₁).1 = min (ℓ * g₁ + m) (n - 1) := rfl
  have ht₂ : (trialSite n ℓ m hn g₂).1 = min (ℓ * g₂ + m) (n - 1) := rfl
  omega

end ChainCuts

end StrongKDesign

end
