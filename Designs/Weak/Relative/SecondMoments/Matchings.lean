import Designs.Weak.Relative.MatchingLabels
import Designs.Weak.Relative.SecondMoments.Architectures

/-!
# Weak 2-designs with relative error from random matchings

Proof of `RelativeDesignMatchings` (`ArchitecturesStatement.lean`): `20 log (16 q n²/ε)` independent
random matchings form a weak 2-design with relative error `ε`.

## Main results

* `half_le_crossingRate_matchingBlock`: the crossing rate of one random matching is at least `1/2`.
  For `j` disjoint nonempty sets that do not cover all sites, the sets and the remaining sites are
  the `j + 1` parts of a partition. If no gate crosses the boundary of one of the sets, then no gate
  joins two parts, which has probability at most `2⁻ʲ`.
* **`relativeDesignMatchings`**.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open StrongKDesign

/-- The crossing rate of one random matching is at least `1/2`, for every number of sites. -/
theorem half_le_crossingRate_matchingBlock (n : ℕ) : 1 / 2 ≤ (matchingBlock n).crossingRate := by
  classical
  refine RandomSchedule.le_crossingRate (by norm_num) (by norm_num) ?_
  intro 𝒜 hne hd hu
  -- the remaining sites
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = univ \ 𝒜.biUnion id := ⟨_, rfl⟩
  have hRmem : ∀ i, i ∈ R ↔ ∀ A ∈ 𝒜, i ∉ A := by
    intro i
    rw [hR, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨-, h⟩ A hA hi
      exact h ⟨A, hA, hi⟩
    · intro h
      refine ⟨mem_univ i, ?_⟩
      rintro ⟨A, hA, hi⟩
      exact h A hA hi
  have hRne : R.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    refine hu (eq_univ_iff_forall.2 fun i => ?_)
    by_contra hi
    have hiR : i ∈ R := by
      rw [hR]
      exact mem_sdiff.2 ⟨mem_univ i, hi⟩
    rw [h] at hiR
    exact notMem_empty i hiR
  have hRA : R ∉ 𝒜 := fun h => by
    obtain ⟨i, hi⟩ := hRne
    exact (hRmem i).1 hi R h hi
  -- the label of a site is the part that contains it
  have hcov : ∀ i, ∃ A, A ∈ insert R 𝒜 ∧ i ∈ A := by
    intro i
    by_cases h : ∃ A ∈ 𝒜, i ∈ A
    · obtain ⟨A, hA, hi⟩ := h
      exact ⟨A, mem_insert_of_mem hA, hi⟩
    · exact ⟨R, mem_insert_self R 𝒜, (hRmem i).2 fun A hA hi => h ⟨A, hA, hi⟩⟩
  choose l hl1 hl2 using hcov
  have huniq : ∀ A ∈ insert R 𝒜, ∀ i ∈ A, l i = A := by
    intro A hA i hi
    rcases mem_insert.1 hA with hAR | hA
    · have hiR : i ∈ R := by
        rw [← hAR]
        exact hi
      rcases mem_insert.1 (hl1 i) with h | h
      · exact h.trans hAR.symm
      · exact absurd (hl2 i) ((hRmem i).1 hiR _ h)
    · rcases mem_insert.1 (hl1 i) with h | h
      · have hiR : i ∈ R := by
          rw [← h]
          exact hl2 i
        exact absurd hi ((hRmem i).1 hiR A hA)
      · by_contra hne'
        have hdis : Disjoint (l i) A := hd (mem_coe.2 h) (mem_coe.2 hA) hne'
        exact disjoint_left.1 hdis (hl2 i) hi
  have himg : insert R 𝒜 ⊆ univ.image l := by
    intro A hA
    have hAne : A.Nonempty := by
      rcases mem_insert.1 hA with h | h
      · rw [h]
        exact hRne
      · exact hne A h
    obtain ⟨i, hi⟩ := hAne
    exact mem_image.2 ⟨i, mem_univ i, huniq A hA i hi⟩
  refine (mean_matchingBlock_le (x := 0) l himg le_rfl zero_le_one _
    fun σ => ?_).trans (le_of_eq ?_)
  · by_cases hc : ∃ A ∈ 𝒜, ∃ e ∈ matchLayer σ, IsConflict A e
    · exact le_trans (le_of_eq (ite_eq_left hc)) (pow_nonneg le_rfl _)
    · -- no gate joins two parts
      have he : Rqc.hitLabels n (l ∘ σ) (insert R 𝒜) = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => hc ?_
        obtain ⟨e, he, hne', _⟩ := exists_edge_of_mem_hitLabels l σ _ ha
        rcases mem_insert.1 (hl1 e.1.1) with h1 | h1
        · rcases mem_insert.1 (hl1 e.1.2) with h2 | h2
          · exact absurd (h1.trans h2.symm) hne'
          · exact ⟨l e.1.2, h2, e, he,
              Or.inr ⟨fun h => hne' (huniq _ (mem_insert_of_mem h2) _ h), hl2 _⟩⟩
        · exact ⟨l e.1.1, h1, e, he,
            Or.inl ⟨hl2 _, fun h => hne' (huniq _ (mem_insert_of_mem h1) _ h).symm⟩⟩
      rw [he, card_empty, pow_zero]
      exact le_of_eq (ite_eq_right hc)
  · have h2 : ((1 : ℝ) + 0) / 2 = 1 - 1 / 2 := by norm_num
    rw [card_insert_of_notMem hRA, Nat.add_sub_cancel, h2]

/-- **Weak 2-designs with relative error from random matchings**, for every `q ≥ 2` and `n ≥ 2`. -/
theorem relativeDesignMatchings : RelativeDesignMatchings := by
  intro n q T _ ε hq hn hε hε1 hT
  have h10 : (10 : ℝ) / (1 / 2) = 20 := by norm_num
  have h :=
      relativeDesignBlocks n q hq hn (1 / 2) ε (List.replicate T (matchingBlock n)) T
      (by norm_num) hε hε1
    (countBlocks_replicate (half_le_crossingRate_matchingBlock n) T).ge (by rw [h10]; exact hT)
  have h2 := (isRelativeDesign_scheduleLaw_iff (q := q) (by omega) _ 2 ε).1 h
  rw [randLaw_concat_matchingBlock] at h2
  refine (isRelativeDesign_scheduleLaw_iff (q := q) (by omega) _ 2 ε).2 ?_
  rw [randLaw_matchingSchedule]
  exact h2

end StrongDesign

end
