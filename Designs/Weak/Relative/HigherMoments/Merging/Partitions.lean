import Designs.Model.Windows
import RqcLean.Channel.CondExp
import Designs.KCopies.Averages.TotalVariation
import Designs.KCopies.Averages.Region
import Designs.KCopies.Step3RegionsToAll.GlueFamilies

/-!
# Relative-error `k`-designs: partitions and the merge recursion

Shared definitions for the proof that every architecture gives weak `k`-designs with relative error
(`Designs/Weak/Relative/HigherMoments/Criteria/Statement.lean`), and the elementary facts about partitions of the sites
that the proof uses.

A partition is a list of pairwise disjoint sets of sites that covers all sites. Empty blocks are allowed and may occur
several times; `nBlocks` counts the nonempty ones. The proof follows the squared norm `procK Y l P` of a matrix after
the gates of the word `l` and the Haar twirls of the blocks of `P`. Removing the last gate of `l` either leaves `P`
alone or replaces it by a mixture of two partitions: the two blocks that the gate joins are merged, or both ends of the
gate are taken out of their blocks and form a block of their own. `MergeRec` records this recursion for a real function
of words and partitions, so that the iteration is arithmetic of real numbers.

## Main definitions

* `ValidP`, `nBlocks`, `singlesP`: partitions, the number of blocks, and the partition into single sites.
* `keepGateP`: the partition after a failed merge, in which the two ends of the gate form one block. `splitP`: the same
  with two single sites instead of that block.
* `splitLoss`, `mergeP`, `MergeRec`: the weight `splitLoss a + splitLoss b` of a failed merge of blocks of `a` and `b`
  sites, the weight `mergeP a b` of the merged partition, and the recursion in the last gate.
* `partCE`, `procK`: the product of the block twirls, and the squared norm that is iterated.
* `PairGapAt`: a lower bound for the gap of one gate that joins two blocks.

## Main results

* `ValidP.perm`, `ValidP.merge`, `ValidP.split`, `ValidP.keepGate`, `validP_singlesP`: the operations on partitions
  give partitions.
* `nBlocks_merge`, `nBlocks_keepGateP_le`: a merge decreases the number of blocks by one, and a failed merge increases
  it by at most one.
* `ValidP.one_le_nBlocks`, `ValidP.nBlocks_le`: a partition of `n ≥ 1` sites has between `1` and `n` nonempty blocks.
* `ValidP.card_blocks`: the nonempty blocks are distinct as sets, because a nonempty set is not disjoint from itself.
* `ValidP.not_absorbed`: if there are two nonempty blocks, then no nonempty block contains all sites.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Partitions as lists of blocks -/

/-- `P` is a partition of the sites: its blocks are pairwise disjoint and cover every site. Blocks may be empty. -/
def ValidP (P : List (Finset (Fin n))) : Prop := P.Pairwise Disjoint ∧ ∀ x, ∃ A ∈ P, x ∈ A

/-- The partition `A :: B :: R` after the two ends of the gate `e` are split off from `A` and `B` as single sites. -/
def splitP (e : Edge n) (A B : Finset (Fin n)) (R : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  A.erase e.1.1 :: {e.1.1} :: B.erase e.1.2 :: {e.1.2} :: R

/-- The partition `A :: B :: R` after a failed merge at the gate `e`: the two ends of `e` are taken out of `A` and `B`
and form one block. The remainders of `A` and `B` may be empty. -/
def keepGateP (e : Edge n) (A B : Finset (Fin n)) (R : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  A.erase e.1.1 :: {e.1.1, e.1.2} :: B.erase e.1.2 :: R

/-- The number of nonempty blocks of `P`. -/
def nBlocks (P : List (Finset (Fin n))) : ℕ := P.countP fun A => decide (A ≠ ∅)

/-- The partition into single sites. -/
def singlesP (n : ℕ) : List (Finset (Fin n)) := (List.finRange n).map fun x => {x}

/-! ## The recursion in the last gate -/

/-- The contribution of a block of `m` sites to the weight of a failed merge: nothing for a single site, `1/4` for two
sites and `1/5` for more. -/
def splitLoss (m : ℕ) : ℝ := if m ≤ 1 then 0 else if m = 2 then 1 / 4 else 1 / 5

/-- The weight of the merged partition when a gate joins blocks of `a` and `b` sites. It is between `1/2` and `1`, and
two single sites always merge. -/
def mergeP (a b : ℕ) : ℝ := 1 - (splitLoss a + splitLoss b)

/-- The recursion in the last gate for a real function `K` of gate words and partitions. The value does not depend on
the order of the blocks, a gate inside a block does not increase it, and a gate that joins two blocks bounds it by a
mixture of the values for the merged partition and for `keepGateP`. -/
structure MergeRec (K : List (Edge n) → List (Finset (Fin n)) → ℝ) : Prop where
  perm : ∀ l P P', ValidP P → P.Perm P' → K l P = K l P'
  inside : ∀ l P (e : Edge n) A, ValidP P → A ∈ P → e.1.1 ∈ A → e.1.2 ∈ A → K (l ++ [e]) P ≤ K l P
  merge : ∀ l (e : Edge n) A B R, ValidP (A :: B :: R) → e.1.1 ∈ A → e.1.2 ∈ B →
    K (l ++ [e]) (A :: B :: R) ≤ mergeP A.card B.card * K l ((A ∪ B) :: R) +
      (1 - mergeP A.card B.card) * K l (keepGateP e A B R)

/-! ## Facts about partitions -/

section VP

variable {n : ℕ}

/-- Reordering the blocks of a partition gives a partition. -/
theorem ValidP.perm {P P' : List (Finset (Fin n))} (h : ValidP P) (hp : P.Perm P') : ValidP P' :=
  ⟨(hp.pairwise_iff fun h => h.symm).1 h.1, fun x => by
    obtain ⟨A, hA, hx⟩ := h.2 x
    exact ⟨A, hp.mem_iff.1 hA, hx⟩⟩

/-- Merging two blocks of a partition gives a partition. -/
theorem ValidP.merge {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (h : ValidP (A :: B :: R)) :
    ValidP ((A ∪ B) :: R) := by
  obtain ⟨hd, hc⟩ := h
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd
  obtain ⟨⟨-, hA⟩, hB, hR⟩ := hd
  refine ⟨List.pairwise_cons.2 ⟨fun S hS => Finset.disjoint_union_left.2 ⟨hA S hS, hB S hS⟩, hR⟩, fun x => ?_⟩
  obtain ⟨S, hS, hx⟩ := hc x
  simp only [List.mem_cons] at hS
  rcases hS with rfl | rfl | hS
  · exact ⟨_, List.mem_cons_self, Finset.mem_union_left _ hx⟩
  · exact ⟨_, List.mem_cons_self, Finset.mem_union_right _ hx⟩
  · exact ⟨S, List.mem_cons_of_mem _ hS, hx⟩

/-- Splitting off one site from each of two blocks of a partition gives a partition. -/
theorem ValidP.split {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (h : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) : ValidP (splitP e A B R) := by
  obtain ⟨hd, hc⟩ := h
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd
  obtain ⟨⟨hAB, hA⟩, hB, hR⟩ := hd
  have s₁ : ({e.1.1} : Finset (Fin n)) ⊆ A := Finset.singleton_subset_iff.2 h₁
  have s₂ : ({e.1.2} : Finset (Fin n)) ⊆ B := Finset.singleton_subset_iff.2 h₂
  have t₁ := Finset.erase_subset e.1.1 A
  have t₂ := Finset.erase_subset e.1.2 B
  constructor
  · simp only [splitP, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _), hAB.mono t₁ t₂, hAB.mono t₁ s₂,
        fun S hS => (hA S hS).mono_left t₁⟩,
      ⟨hAB.mono s₁ t₂, hAB.mono s₁ s₂, fun S hS => (hA S hS).mono_left s₁⟩,
      ⟨Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _), fun S hS => (hB S hS).mono_left t₂⟩,
      fun S hS => (hB S hS).mono_left s₂, hR⟩
  · intro x
    simp only [splitP, List.mem_cons, exists_eq_or_imp, Finset.mem_erase, Finset.mem_singleton]
    obtain ⟨S, hS, hx⟩ := hc x
    simp only [List.mem_cons] at hS
    rcases hS with rfl | rfl | hS
    · by_cases hxe : x = e.1.1
      · exact Or.inr (Or.inl hxe)
      · exact Or.inl ⟨hxe, hx⟩
    · by_cases hxe : x = e.1.2
      · exact Or.inr (Or.inr (Or.inr (Or.inl hxe)))
      · exact Or.inr (Or.inr (Or.inl ⟨hxe, hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨S, hS, hx⟩)))

/-- A failed merge gives a partition. -/
theorem ValidP.keepGate {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))}
    (h : ValidP (A :: B :: R)) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) : ValidP (keepGateP e A B R) := by
  have h3 := ((h.split h₁ h₂).perm (P' := {e.1.1} :: {e.1.2} :: A.erase e.1.1 :: B.erase e.1.2 :: R)
    ((List.Perm.swap _ _ _).trans ((List.perm_middle (l₁ := [A.erase e.1.1, B.erase e.1.2])).cons _))).merge
  rw [← Finset.insert_eq] at h3
  exact h3.perm (List.Perm.swap _ _ _)

/-- The single sites form a partition. -/
theorem validP_singlesP (n : ℕ) : ValidP (singlesP n) := by
  refine ⟨List.pairwise_map.2 ((List.nodup_finRange n).imp fun h => Finset.disjoint_singleton.2 h), fun x => ?_⟩
  exact ⟨{x}, List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩, Finset.mem_singleton_self x⟩

/-- A nonempty block at the front adds one to the number of blocks, an empty block adds nothing. -/
theorem nBlocks_cons (A : Finset (Fin n)) (P : List (Finset (Fin n))) :
    nBlocks (A :: P) = nBlocks P + if A = ∅ then 0 else 1 := by
  by_cases h : A = ∅ <;> simp [nBlocks, h]

/-- A merge of two nonempty blocks decreases the number of blocks by one. -/
theorem nBlocks_merge {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (h₁ : e.1.1 ∈ A)
    (h₂ : e.1.2 ∈ B) : nBlocks ((A ∪ B) :: R) + 1 = nBlocks (A :: B :: R) := by
  have hA := Finset.ne_empty_of_mem h₁
  have hB := Finset.ne_empty_of_mem h₂
  have hAB := Finset.ne_empty_of_mem (Finset.mem_union_left B h₁)
  simp only [nBlocks_cons, hA, hB, hAB, ite_false]

/-- A failed merge increases the number of blocks by at most one. -/
theorem nBlocks_keepGateP_le {e : Edge n} {A B : Finset (Fin n)} {R : List (Finset (Fin n))} (h₁ : e.1.1 ∈ A)
    (h₂ : e.1.2 ∈ B) : nBlocks (keepGateP e A B R) ≤ nBlocks (A :: B :: R) + 1 := by
  have hA := Finset.ne_empty_of_mem h₁
  have hB := Finset.ne_empty_of_mem h₂
  simp only [keepGateP, nBlocks_cons, hA, hB, ite_false]
  split_ifs <;> omega

/-- A partition of at least one site has a nonempty block. -/
theorem ValidP.one_le_nBlocks {P : List (Finset (Fin n))} (h : ValidP P) (hn : 1 ≤ n) : 1 ≤ nBlocks P := by
  obtain ⟨A, hA, hx⟩ := h.2 ⟨0, hn⟩
  exact List.countP_pos_iff.2 ⟨A, hA, decide_eq_true (Finset.ne_empty_of_mem hx)⟩

/-- The nonempty blocks of a partition are distinct as sets, so `nBlocks` is the cardinality of the set of nonempty
blocks. -/
theorem ValidP.card_blocks {P : List (Finset (Fin n))} (h : ValidP P) :
    (P.toFinset.filter fun A => A ≠ ∅).card = nBlocks P := by
  have hnd : (P.filter fun A => decide (A ≠ ∅)).Nodup := by
    refine List.Pairwise.imp_of_mem (fun {A B} hA _ hAB hEq => ?_) (h.1.filter _)
    subst hEq
    exact of_decide_eq_true (List.mem_filter.1 hA).2 (disjoint_self.1 hAB)
  rw [nBlocks, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
  simp

/-- Two different blocks of a partition are disjoint. -/
theorem ValidP.disjoint_of_ne {P : List (Finset (Fin n))} (h : ValidP P) {A B : Finset (Fin n)} (hA : A ∈ P)
    (hB : B ∈ P) (hne : A ≠ B) : Disjoint A B :=
  h.1.forall hA hB hne

/-- A partition of `n` sites has at most `n` nonempty blocks. -/
theorem ValidP.nBlocks_le {P : List (Finset (Fin n))} (h : ValidP P) : nBlocks P ≤ n := by
  rw [← h.card_blocks]
  refine (Finset.card_le_card_biUnion (f := id) (fun A hA B hB hne => ?_) fun A hA => ?_).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  · simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_ofPred_eq] at hA hB
    exact h.disjoint_of_ne hA.1 hB.1 hne
  · exact Finset.nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hA).2

/-- In a partition with at least two nonempty blocks no nonempty block contains all sites. -/
theorem ValidP.not_absorbed {P : List (Finset (Fin n))} (h : ValidP P) (h₂ : 2 ≤ nBlocks P) {A : Finset (Fin n)}
    (hA : A ∈ P) (hne : A.Nonempty) : ¬ Absorbed A := by
  rintro (h0 | hu)
  · exact hne.ne_empty h0
  · rw [← h.card_blocks] at h₂
    obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne h₂ A
    obtain ⟨hB, hB0⟩ := Finset.mem_filter.1 hB
    have hd := h.disjoint_of_ne (List.mem_toFinset.1 hB) hA hBA
    rw [hu] at hd
    exact hB0 (Finset.eq_empty_of_forall_notMem fun x hx => Finset.disjoint_left.1 hd hx (Finset.mem_univ x))

end VP

/-! ## Block twirls and the squared norm -/

section Op

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The product of the Haar twirls of the blocks of `P`, acting on `t` copies of the register and a reference `α`. -/
def partCE (P : List (Finset (Fin n))) :
    Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ →ₗ[ℂ] Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ :=
  ceComp (regionCE (q := q) t 0 α) P

/-- The squared Hilbert-Schmidt norm of `Y` after the gate twirls along the word `l` and the twirls of the blocks of
`P`. -/
def procK (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l : List (Edge n))
    (P : List (Finset (Fin n))) : ℝ :=
  hsN (partCE t α P (chanList t 0 α l Y))

/-- The gate twirl on `e` has gap at least `c` between the blocks `A` and `B`: it shrinks the squared norm by `1 - c` on
matrices that the twirls of `A` and `B` fix and the twirl of `A ∪ B` maps to zero. -/
def PairGapAt (q : ℕ) (A B : Finset (Fin n)) (e : Edge n) (c : ℝ) : Prop :=
  ∀ V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, regionCE t 0 α A V = V → regionCE t 0 α B V = V →
    regionCE t 0 α (A ∪ B) V = 0 → hsN (gateCE t 0 α e V) ≤ (1 - c) * hsN V

end Op

end StrongKDesign

end
