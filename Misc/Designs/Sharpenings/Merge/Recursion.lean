import Designs.Weak.Relative.HigherMoments.Merging.Merge
import Misc.Designs.Sharpenings.Merge.Merging

/-!
# The merge recursion with the merging bound

The squared norm `procK Y l P` after the gates of `l` and the twirls of the blocks of `P` satisfies the recursion
`MergeRecC` with the weight `1 - mergeLoss q > 1/2` of the merged partition. After a failed merge the two ends of the
gate form one block (`keepGateP`), so the number of blocks increases by at most one.

## Main results

* **`mergeRecursionBound`**: the proof of `MergeRecursionBound`.
* `ValidP.keepGate`, `nBlocks_merge`, `nBlocks_keepGateP_le`: the partition after a failed merge, and the numbers of
  blocks after both outcomes.

The proof is that of `mergeRec_procK`, with `hsN_merge_le` for the partition `keepGateP`: its block `{x, y}` lies inside
the gate, so the twirl of the gate absorbs it.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n : ℕ} {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}

/-- A failed merge gives a partition. -/
theorem ValidP.keepGate (h : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    ValidP (keepGateP e A B R) := by
  have h3 := ((h.split h₁ h₂).perm (P' := {e.1.1} :: {e.1.2} :: A.erase e.1.1 :: B.erase e.1.2 :: R)
    ((List.Perm.swap _ _ _).trans ((List.perm_middle (l₁ := [A.erase e.1.1, B.erase e.1.2])).cons _))).merge
  rw [← Finset.insert_eq] at h3
  exact h3.perm (List.Perm.swap _ _ _)

/-- A merge of two nonempty blocks decreases the number of blocks by one. -/
theorem nBlocks_merge (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    nBlocks ((A ∪ B) :: R) + 1 = nBlocks (A :: B :: R) := by
  have hA := Finset.ne_empty_of_mem h₁
  have hB := Finset.ne_empty_of_mem h₂
  have hAB := Finset.ne_empty_of_mem (Finset.mem_union_left B h₁)
  simp only [nBlocks_cons, hA, hB, hAB, ite_false]

/-- A failed merge increases the number of blocks by at most one. -/
theorem nBlocks_keepGateP_le (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    nBlocks (keepGateP e A B R) ≤ nBlocks (A :: B :: R) + 1 := by
  have hA := Finset.ne_empty_of_mem h₁
  have hB := Finset.ne_empty_of_mem h₂
  simp only [keepGateP, nBlocks_cons, hA, hB, ite_false]
  split_ifs <;> omega

/-- **The merge recursion with the weight `1 - mergeLoss q`**: the proof of `MergeRecursionBound`. -/
theorem mergeRecursionBound : MergeRecursionBound := fun n q t α _ _ Y hq => {
  perm := fun l P P' hP h => by unfold procK; rw [partCE_perm t α hP.1 h]
  inside := fun l P e A hP hA h₁ h₂ => by
    unfold procK
    rw [chanList_append, chanList_cons, chanList_nil, gateCE_eq_regionCE_pair,
      partCE_regionCE t α hP.1 hA (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂))]
  merge := fun l e A B R hP h₁ h₂ => by
    have hP1 := hP.1
    have hM := hP.merge.1
    have hAB : Disjoint A B := (List.pairwise_cons.1 hP1).1 B (by simp)
    have hAR : ∀ S ∈ R, Disjoint A S := fun S hS => (List.pairwise_cons.1 hP1).1 S (by simp [hS])
    have hBR : ∀ S ∈ R, Disjoint B S := (List.pairwise_cons.1 (List.pairwise_cons.1 hP1).2).1
    have hpair : ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ A ∪ B :=
      Finset.insert_subset (Finset.mem_union_left _ h₁) (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ h₂))
    unfold procK
    rw [chanList_append, chanList_cons, chanList_nil]
    refine hsN_merge_le (isCondExp_partCE t α hP1) (isCondExp_gateCE t 0 α e) (isCondExp_partCE t α hM)
      (isCondExp_partCE t α (hP.keepGate h₁ h₂).1) (partCE_partCE_of_refines t α hM ?_) ?_
      (partCE_partCE_of_refines t α hM ?_) (partCE_gateCE_partCE t α hP1 e ?_) ?_ ?_ _
    · intro S hS
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | hS
      · exact ⟨_, List.mem_cons_self, Finset.subset_union_left⟩
      · exact ⟨_, List.mem_cons_self, Finset.subset_union_right⟩
      · exact ⟨S, List.mem_cons_of_mem _ hS, subset_rfl⟩
    · intro X
      rw [gateCE_eq_regionCE_pair, regionCE_partCE t α hM List.mem_cons_self hpair]
    · intro S hS
      simp only [keepGateP, List.mem_cons] at hS
      rcases hS with rfl | rfl | rfl | hS
      · exact ⟨_, List.mem_cons_self, (Finset.erase_subset _ _).trans Finset.subset_union_left⟩
      · exact ⟨_, List.mem_cons_self, hpair⟩
      · exact ⟨_, List.mem_cons_self, (Finset.erase_subset _ _).trans Finset.subset_union_right⟩
      · exact ⟨S, List.mem_cons_of_mem _ hS, subset_rfl⟩
    · intro S hS
      have n₁ : e.1.1 ∉ B := Finset.disjoint_left.1 hAB h₁
      have n₂ : e.1.2 ∉ A := Finset.disjoint_right.1 hAB h₂
      simp only [keepGateP, List.mem_cons] at hS
      rcases hS with rfl | rfl | rfl | hS
      · exact Or.inr ⟨by simp [n₂], A, by simp, Finset.erase_subset _ _⟩
      · exact Or.inl subset_rfl
      · exact Or.inr ⟨by simp [n₁], B, by simp, Finset.erase_subset _ _⟩
      · exact Or.inr ⟨by simp [Finset.disjoint_left.1 (hAR S hS) h₁, Finset.disjoint_left.1 (hBR S hS) h₂],
          S, by simp [hS], subset_rfl⟩
    · unfold mergeLoss; split_ifs <;> [norm_num; exact sub_lt_self 1 (by positivity)]
    · intro V hV hFV
      have fix : ∀ S ∈ A :: B :: R, regionCE t 0 α S V = V := fun S hS => by
        rw [← hV, regionCE_partCE t α hP1 hS subset_rfl]
      refine mergingBound n q t α A B e hq hAB h₁ h₂ V (fix A (by simp)) (fix B (by simp)) ?_
      -- the twirls of the other blocks do nothing on `V`
      have hR : partCE t α R V = V := by
        rw [← hV, partCE_partCE_of_refines t α hP1 fun S hS => ⟨S, by simp [hS], subset_rfl⟩]
      have hd : ∀ S ∈ R, Disjoint (A ∪ B) S := fun S hS => Finset.disjoint_union_left.2 ⟨hAR S hS, hBR S hS⟩
      rw [← hFV, siteTw_partCE_cons, siteTw_regionCE_partCE_comm t α hd, hR] }

end StrongKDesign

end
