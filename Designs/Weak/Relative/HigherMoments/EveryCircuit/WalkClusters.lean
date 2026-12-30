import Designs.Weak.Relative.HigherMoments.OneCopy.SmoothOverlap

/-!
# Cutting a walk through the blocks into clusters

A walk `B 0, …, B m` visits all nonempty blocks of a partition, some of them more than once. This file cuts the walk at
times `τ 0 = 0 < τ 1 < ⋯` such that the sites that are visited for the first time between two cuts form a cluster of
large dimension, but not without the last block. The sites that are left at the end are few.

Two neighbouring clusters are in the union of the blocks that are visited between `τ i` and `τ (i + 2)`. A step of the
walk is in at most two of these parts, so the costs of all parts add up to at most twice the costs of the walk.

## Main definitions and results

* `visited B j`: the union of the first `j` blocks of the walk;
* `exists_cuts`: the times of the cuts;
* **`exists_walk_clusters`**: the clusters, for any notion `big` of a large set.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {B : ℕ → Finset (Fin n)}

/-- The union of the blocks `B 0, …, B (j - 1)`. -/
def visited (B : ℕ → Finset (Fin n)) (j : ℕ) : Finset (Fin n) := (Finset.range j).biUnion B

theorem mem_visited {j : ℕ} {x : Fin n} : x ∈ visited B j ↔ ∃ i < j, x ∈ B i := by
  simp only [visited, Finset.mem_biUnion, Finset.mem_range]

theorem visited_mono {i j : ℕ} (h : i ≤ j) : visited B i ⊆ visited B j := fun x hx => by
  obtain ⟨l, hl, hx⟩ := mem_visited.1 hx
  exact mem_visited.2 ⟨l, lt_of_lt_of_le hl h, hx⟩

theorem visited_succ (j : ℕ) : visited B (j + 1) = visited B j ∪ B j := by
  ext x
  rw [Finset.mem_union, mem_visited, mem_visited]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inl ⟨i, h, hx⟩
    · subst h
      exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
    · exact ⟨j, Nat.lt_succ_self j, hx⟩

/-- **The times of the cuts**, beginning at the time `a`. A set of sites is a cluster as soon as it is `big`. -/
theorem exists_cuts (B : ℕ → Finset (Fin n)) {big : Finset (Fin n) → Prop} (h0 : ¬big ∅) (e : ℕ) :
    ∀ k a : ℕ, a ≤ e → e ≤ a + k → ∃ (g : ℕ) (τ : ℕ → ℕ), τ 0 = a ∧ (∀ i, τ i ≤ τ (i + 1)) ∧ (∀ i, τ i ≤ e) ∧
      (∀ i < g, τ i < τ (i + 1) ∧ big (visited B (τ (i + 1)) \ visited B (τ i)) ∧
        ¬big (visited B (τ (i + 1) - 1) \ visited B (τ i))) ∧
      ¬big (visited B e \ visited B (τ g)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro a ha he
    obtain rfl : a = e := le_antisymm ha he
    refine ⟨0, fun _ => a, rfl, fun _ => le_rfl, fun _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rwa [Finset.sdiff_self]
  | succ k ih =>
    intro a ha he
    by_cases h : ∃ b, b ≤ e ∧ big (visited B b \ visited B a)
    · obtain ⟨b, hb⟩ : ∃ b, b = Nat.find h := ⟨_, rfl⟩
      obtain ⟨h1, h2⟩ := Nat.find_spec h
      rw [← hb] at h1 h2
      have hab : a < b := by
        by_contra hba
        rw [Finset.sdiff_eq_empty_iff_subset.2 (visited_mono (not_lt.1 hba))] at h2
        exact h0 h2
      have h3 : ¬big (visited B (b - 1) \ visited B a) := fun h4 =>
        Nat.find_min h (m := b - 1) (by omega) ⟨by omega, h4⟩
      obtain ⟨g, τ, t0, t1, t2, t3, t4⟩ := ih b h1 (by omega)
      let σ : ℕ → ℕ := fun i => Nat.casesOn i a τ
      have hσ0 : σ 0 = a := rfl
      have hσ : ∀ i, σ (i + 1) = τ i := fun _ => rfl
      refine ⟨g + 1, σ, hσ0, fun i => ?_, fun i => ?_, fun i hi => ?_, ?_⟩
      · cases i with
        | zero =>
          rw [hσ0, hσ, t0]
          exact hab.le
        | succ i =>
          rw [hσ, hσ]
          exact t1 i
      · cases i with
        | zero => exact ha
        | succ i => exact t2 i
      · cases i with
        | zero =>
          rw [hσ0, hσ, t0]
          exact ⟨hab, h2, h3⟩
        | succ i =>
          rw [hσ, hσ]
          exact t3 i (Nat.lt_of_succ_lt_succ hi)
      · rw [hσ]
        exact t4
    · refine ⟨0, fun _ => a, rfl, fun _ => le_rfl, fun _ => ha, fun i hi => absurd hi (Nat.not_lt_zero i), fun h1 => ?_⟩
      exact h ⟨e, le_rfl, h1⟩

/-- **The shape of a cluster**: a set that is not big, and one block. -/
theorem exists_cluster_shape {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) {big : Finset (Fin n) → Prop}
    {a b : ℕ} (hab : a < b) (hB : ∀ i < b, B i ∈ P) (h1 : big (visited B b \ visited B a))
    (h2 : ¬big (visited B (b - 1) \ visited B a)) :
    ∃ S A : Finset (Fin n), visited B b \ visited B a = S ∪ A ∧ Disjoint S A ∧ ¬big S ∧ A ∈ P := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  have hac : a ≤ c := Nat.le_of_lt_succ hab
  have hd : Disjoint (visited B c) (B c) := by
    by_contra hne
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.1 hne
    obtain ⟨l, hl, hxl⟩ := mem_visited.1 hx1
    rcases eq_or_disjoint_of_mem hP (hB l (Nat.lt_succ_of_lt hl)) (hB c (Nat.lt_succ_self c)) with h | h
    · have h3 : visited B (c + 1) = visited B c := by
        rw [visited_succ, ← h]
        exact Finset.union_eq_left.2 fun y hy => mem_visited.2 ⟨l, hl, hy⟩
      rw [h3] at h1
      exact h2 h1
    · exact Finset.disjoint_left.1 h hxl hx2
  refine ⟨visited B c \ visited B a, B c, ?_, Finset.disjoint_of_subset_left Finset.sdiff_subset hd, h2,
    hB c (Nat.lt_succ_self c)⟩
  rw [visited_succ, Finset.union_sdiff_distrib,
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left (visited_mono hac) hd).symm]

/-- The costs of the parts between `τ i` and `τ (i + 2)`, where `s` is the cost up to a cut. -/
theorem sum_two_steps (s : ℕ → ℝ) (G : ℕ) :
    ∑ i ∈ Finset.range G, (s (i + 2) - s i) = s (G + 1) + s G - s 1 - s 0 := by
  induction G with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    ring
  | succ G ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **The clusters of a walk.** The clusters `W i`, `i < g`, are disjoint and big, each is the union of a set that is
not big and of one block, and what is left, `S₀`, is not big. Two neighbouring clusters are in the union of the blocks
between the times `u i` and `v i`, and the costs of these parts of the walk are at most twice the costs of the walk. -/
theorem exists_walk_clusters {P : List (Finset (Fin n))} (hP : ValidP P) {m : ℕ} {c : ℕ → ℝ}
    (hB : ∀ i ≤ m, B i ∈ P ∧ (B i).Nonempty) (hall : ∀ A ∈ P, A.Nonempty → ∃ i ≤ m, B i = A) (hc : ∀ i, 0 ≤ c i)
    {big : Finset (Fin n) → Prop} (h0 : ¬big ∅) :
    ∃ (g : ℕ) (W : ℕ → Finset (Fin n)) (S₀ : Finset (Fin n)) (u v : ℕ → ℕ), g ≤ m + 1 ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i < g, big (W i) ∧ ∃ S A : Finset (Fin n), W i = S ∪ A ∧ Disjoint S A ∧ ¬big S ∧ A ∈ P) ∧ ¬big S₀ ∧
      ValidP (S₀ :: List.ofFn fun i : Fin g => W i) ∧
      (∀ i, i + 1 < g → u i ≤ v i ∧ v i ≤ m ∧ W i ∪ W (i + 1) ⊆ (Finset.Icc (u i) (v i)).biUnion B) ∧
      ∑ i ∈ Finset.range (g - 1), ∑ l ∈ Finset.Ico (u i) (v i), c l ≤ 2 * ∑ l ∈ Finset.range m, c l := by
  classical
  obtain ⟨g, τ, t0, t1, t2, t3, t4⟩ := exists_cuts B h0 (m + 1) (m + 1) 0 (Nat.zero_le _) (by omega)
  have hτ : Monotone τ := monotone_nat_of_le_succ t1
  have hge : ∀ i ≤ g, i ≤ τ i := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih => exact fun hi => Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hi)) (t3 i hi).1)
  have hv0 : visited B (τ 0) = ∅ := by
    rw [t0]
    rfl
  have hWsub : ∀ i, visited B (τ (i + 1)) \ visited B (τ i) ⊆ visited B (τ (i + 1)) := fun i => Finset.sdiff_subset
  have hdlt : ∀ i j, i < j → Disjoint (visited B (τ (i + 1)) \ visited B (τ i))
      (visited B (τ (j + 1)) \ visited B (τ j)) := fun i j hij =>
    Finset.disjoint_of_subset_left ((hWsub i).trans (visited_mono (hτ (Nat.succ_le_of_lt hij)))) Finset.disjoint_sdiff
  have hdis : ∀ i j, i ≠ j → Disjoint (visited B (τ (i + 1)) \ visited B (τ i))
      (visited B (τ (j + 1)) \ visited B (τ j)) := fun i j hij => by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hdlt i j h
    · exact (hdlt j i h).symm
  have hpart : ∀ i, i + 1 < g → τ i ≤ τ (i + 2) - 1 ∧ τ (i + 2) - 1 ≤ m := fun i hi => by
    have h1 := (t3 i (Nat.lt_of_succ_lt hi)).1
    have h2 := (t3 (i + 1) hi).1
    have h3 := t2 (i + 2)
    have h4 : i + 1 + 1 = i + 2 := rfl
    rw [h4] at h2
    omega
  refine ⟨g, fun i => visited B (τ (i + 1)) \ visited B (τ i), visited B (m + 1) \ visited B (τ g), τ,
    fun i => τ (i + 2) - 1, (hge g le_rfl).trans (t2 g), hdis, fun i hi => ?_, t4, ⟨?_, fun x => ?_⟩,
    fun i hi => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := t3 i hi
    exact ⟨h2, exists_cluster_shape hP.1 h1
      (fun l hl => (hB l (Nat.le_of_lt_succ (lt_of_lt_of_le hl (t2 (i + 1))))).1) h2 h3⟩
  · refine List.pairwise_cons.2 ⟨fun A hA => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
      exact (Finset.disjoint_of_subset_left ((hWsub i).trans (visited_mono (hτ (Nat.succ_le_of_lt i.2))))
        Finset.disjoint_sdiff).symm
    · exact List.pairwise_ofFn.2 fun i j hij => hdlt i j hij
  · obtain ⟨A, hA, hxA⟩ := hP.2 x
    obtain ⟨l, hl, rfl⟩ := hall A hA ⟨x, hxA⟩
    have hx : x ∈ visited B (m + 1) := mem_visited.2 ⟨l, Nat.lt_succ_of_le hl, hxA⟩
    by_cases hxg : x ∈ visited B (τ g)
    · have hex : ∃ i, x ∈ visited B (τ i) := ⟨g, hxg⟩
      obtain ⟨i, hi⟩ : ∃ i, i = Nat.find hex := ⟨_, rfl⟩
      have h1 := Nat.find_spec hex
      have h2 : i ≤ g := by rw [hi]; exact Nat.find_min' hex hxg
      rw [← hi] at h1
      cases i with
      | zero =>
        rw [hv0] at h1
        exact absurd h1 (Finset.notMem_empty x)
      | succ i =>
        have h3 : x ∉ visited B (τ i) := Nat.find_min hex (m := i) (by omega)
        exact ⟨_, List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).2 ⟨⟨i, h2⟩, rfl⟩), Finset.mem_sdiff.2 ⟨h1, h3⟩⟩
    · exact ⟨_, List.mem_cons_self, Finset.mem_sdiff.2 ⟨hx, hxg⟩⟩
  · obtain ⟨h1, h2⟩ := hpart i hi
    refine ⟨h1, h2, fun x hx => ?_⟩
    have h3 : x ∈ visited B (τ (i + 2)) ∧ x ∉ visited B (τ i) := by
      rcases Finset.mem_union.1 hx with h | h
      · exact ⟨visited_mono (hτ (Nat.le_succ (i + 1))) (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2⟩
      · exact ⟨(Finset.mem_sdiff.1 h).1, fun h' => (Finset.mem_sdiff.1 h).2 (visited_mono (hτ (Nat.le_succ i)) h')⟩
    obtain ⟨l, hl, hxl⟩ := mem_visited.1 h3.1
    have h4 : τ i ≤ l := by
      by_contra h5
      exact h3.2 (mem_visited.2 ⟨l, not_le.1 h5, hxl⟩)
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_Icc.2 ⟨h4, Nat.le_sub_one_of_lt hl⟩, hxl⟩
  · -- the costs
    obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun i => ∑ l ∈ Finset.range (min (τ i) m), c l := ⟨_, rfl⟩
    have hs0 : ∀ i, 0 ≤ s i := fun i => by
      rw [hs]
      exact Finset.sum_nonneg fun l _ => hc l
    have hmono : ∀ {i j : ℕ}, i ≤ j → ∑ l ∈ Finset.range i, c l ≤ ∑ l ∈ Finset.range j, c l := fun h =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun l _ _ => hc l
    have hs1 : ∀ i, s i ≤ ∑ l ∈ Finset.range m, c l := fun i => by
      rw [hs]
      exact hmono (min_le_right _ _)
    have h1 : ∀ i ∈ Finset.range (g - 1), ∑ l ∈ Finset.Ico (τ i) (τ (i + 2) - 1), c l ≤ s (i + 2) - s i :=
        fun i hi => by
      have hi' : i + 1 < g := by
        have := Finset.mem_range.1 hi
        omega
      obtain ⟨h2, h3⟩ := hpart i hi'
      have h4 : min (τ i) m = τ i := min_eq_left (h2.trans h3)
      rw [Finset.sum_Ico_eq_sub _ h2, hs]
      simp only [h4]
      exact sub_le_sub_right (hmono (le_min (Nat.sub_le _ _) h3)) _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [sum_two_steps]
    linarith only [hs0 0, hs0 1, hs1 (g - 1), hs1 (g - 1 + 1)]

end StrongKDesign

end
