import Misc.Designs.Sharpenings.GridWeakThird.RegionGap
import Misc.Designs.Sharpenings.GridWeakThird.Words

/-!
# A word on a part of the sites changes the partition there

A gap of a word `A` on the sites of `S` gives a mixture of two partitions (`BrickWalls.hsN_le_mix`).

* `procK_erode_le`: a word can always be dropped if the sites whose cone leaves their block become single sites.
* `procK_join_le`: for any partition `P`. With weight `1 - δ` all blocks that meet `S` are joined, and with weight `δ` the
  sites of `looseSet` become single sites. In both cases a set whose cone was inside a block stays inside a block.
* `procK_jump_le`: for a block `G` of `P` and single sites `S`, and a gap on matrices that the twirl of `G` also fixes.
* `procK_periods_le`: `v` periods in the cone of a connected set `U` put `U` into one block, except with weight `r^v`,
  `r = 2q/(q² + 1)`.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (box dg cone cuts slab wt)

section General

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## Blocks of the changed partitions -/

private theorem mem_singlesOn {S B : Finset (Fin n)} : B ∈ singlesOn S ↔ ∃ x ∈ S, B = {x} := by
  unfold singlesOn
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, hxB⟩
    exact ⟨x, by simpa using (List.mem_filter.1 hx).2, hxB.symm⟩
  · rintro ⟨x, hx, hxB⟩
    exact ⟨x, List.mem_filter.2 ⟨List.mem_finRange x, by simpa using hx⟩, hxB.symm⟩

private theorem mem_map_sdiff {P : List (Finset (Fin n))} {S B : Finset (Fin n)} :
    B ∈ P.map (· \ S) ↔ ∃ A ∈ P, B = A \ S := by
  rw [List.mem_map]
  constructor
  · rintro ⟨A, hA, hAB⟩
    exact ⟨A, hA, hAB.symm⟩
  · rintro ⟨A, hA, hAB⟩
    exact ⟨A, hA, hAB.symm⟩

private theorem mem_isoP {P : List (Finset (Fin n))} {S B : Finset (Fin n)} :
    B ∈ isoP P S ↔ (∃ x ∈ S, B = {x}) ∨ ∃ A ∈ P, B = A \ S := by
  unfold isoP
  rw [List.mem_append, mem_singlesOn, mem_map_sdiff]

private theorem mem_glueP {P : List (Finset (Fin n))} {S B : Finset (Fin n)} :
    B ∈ glueP P S ↔ B = S ∨ ∃ A ∈ P, B = A \ S := by
  unfold glueP
  rw [List.mem_cons, mem_map_sdiff]

private theorem mem_joinP {P : List (Finset (Fin n))} {S B : Finset (Fin n)} :
    B ∈ joinP P S ↔ B = joinSet P S ∨ (B ∈ P ∧ Disjoint B S) := by
  rw [joinP_eq, List.mem_cons, List.mem_filter, decide_eq_true_eq]

private theorem mem_looseSet {W : List (Edge n)} {P : List (Finset (Fin n))} {x : Fin n} :
    x ∈ looseSet W P ↔ ∀ A ∈ P, ¬ cone W {x} ⊆ A := by
  unfold looseSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

/-- Two blocks with a common site are equal. -/
private theorem block_eq_of_mem {P : List (Finset (Fin n))} (hP : ValidP P) {A B : Finset (Fin n)} (hA : A ∈ P)
    (hB : B ∈ P) {x : Fin n} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  exact Finset.disjoint_left.1 (hP.disjoint_of_ne hA hB hne) hxA hxB

private theorem pairwise_map_sdiff {P : List (Finset (Fin n))} (hP : P.Pairwise Disjoint) (S : Finset (Fin n)) :
    (P.map (· \ S)).Pairwise Disjoint :=
  List.pairwise_map.2 (hP.imp fun h => h.mono Finset.sdiff_subset Finset.sdiff_subset)

private theorem pairwise_singlesOn (S : Finset (Fin n)) : (singlesOn S).Pairwise Disjoint := by
  have h : ((List.finRange n).filter (· ∈ S)).Pairwise (· ≠ ·) := (List.nodup_finRange n).filter _
  unfold singlesOn
  exact List.pairwise_map.2 (h.imp fun h' => Finset.disjoint_singleton.2 h')

theorem validP_isoP {P : List (Finset (Fin n))} (hP : ValidP P) (S : Finset (Fin n)) : ValidP (isoP P S) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold isoP
    refine List.pairwise_append.2 ⟨pairwise_singlesOn S, pairwise_map_sdiff hP.1 S, fun A hA B hB => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_singlesOn.1 hA
    obtain ⟨C, -, rfl⟩ := mem_map_sdiff.1 hB
    exact Finset.disjoint_singleton_left.2 fun h => (Finset.mem_sdiff.1 h).2 hx
  · by_cases hx : x ∈ S
    · exact ⟨{x}, mem_isoP.2 (Or.inl ⟨x, hx, rfl⟩), Finset.mem_singleton_self x⟩
    · obtain ⟨A, hA, hxA⟩ := hP.2 x
      exact ⟨A \ S, mem_isoP.2 (Or.inr ⟨A, hA, rfl⟩), Finset.mem_sdiff.2 ⟨hxA, hx⟩⟩

theorem validP_glueP {P : List (Finset (Fin n))} (hP : ValidP P) (S : Finset (Fin n)) : ValidP (glueP P S) := by
  refine ⟨?_, fun x => ?_⟩
  · unfold glueP
    refine List.pairwise_cons.2 ⟨fun B hB => ?_, pairwise_map_sdiff hP.1 S⟩
    obtain ⟨C, -, rfl⟩ := mem_map_sdiff.1 hB
    exact Finset.disjoint_sdiff
  · by_cases hx : x ∈ S
    · exact ⟨S, mem_glueP.2 (Or.inl rfl), hx⟩
    · obtain ⟨A, hA, hxA⟩ := hP.2 x
      exact ⟨A \ S, mem_glueP.2 (Or.inr ⟨A, hA, rfl⟩), Finset.mem_sdiff.2 ⟨hxA, hx⟩⟩

theorem validP_joinP {P : List (Finset (Fin n))} (hP : ValidP P) (S : Finset (Fin n)) : ValidP (joinP P S) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [joinP_eq]
    refine List.pairwise_cons.2 ⟨fun B hB => ?_, hP.1.filter _⟩
    rw [List.mem_filter, decide_eq_true_eq] at hB
    exact disjoint_joinSet hP hB.1 hB.2
  · obtain ⟨A, hA, hxA⟩ := hP.2 x
    by_cases h : Disjoint A S
    · exact ⟨A, mem_joinP.2 (Or.inr ⟨hA, h⟩), hxA⟩
    · exact ⟨joinSet P S, mem_joinP.2 (Or.inl rfl), mem_joinSet.2 ⟨A, hA, hxA, h⟩⟩

/-- `S` is inside a block of `joinP P S`. -/
theorem exists_subset_joinP {P : List (Finset (Fin n))} (hP : ValidP P) (S : Finset (Fin n)) :
    ∃ A ∈ joinP P S, S ⊆ A :=
  ⟨joinSet P S, mem_joinP.2 (Or.inl rfl), subset_joinSet hP S⟩

theorem erodes_nil (P : List (Finset (Fin n))) : Erodes [] P P := fun _ h => h

theorem erodes_joinP (W : List (Edge n)) (P : List (Finset (Fin n))) (S : Finset (Fin n)) : Erodes W P (joinP P S) := by
  rintro Q ⟨A, hA, hQ⟩
  have hQA : Q ⊆ A := (GridWeak.subset_cone W Q).trans hQ
  by_cases h : Disjoint A S
  · exact ⟨A, mem_joinP.2 (Or.inr ⟨hA, h⟩), hQA⟩
  · exact ⟨joinSet P S, mem_joinP.2 (Or.inl rfl), fun x hx => mem_joinSet.2 ⟨A, hA, hQA hx, h⟩⟩

theorem erodes_looseSet (W : List (Edge n)) (P : List (Finset (Fin n))) : Erodes W P (isoP P (looseSet W P)) := by
  rintro Q ⟨A, hA, hQ⟩
  refine ⟨A \ looseSet W P, mem_isoP.2 (Or.inr ⟨A, hA, rfl⟩), fun x hx => Finset.mem_sdiff.2 ⟨?_, fun h => ?_⟩⟩
  · exact hQ (GridWeak.subset_cone W Q hx)
  · exact mem_looseSet.1 h A hA ((cone_mono W (Finset.singleton_subset_iff.2 hx)).trans hQ)

/-- The word is read from its end: first `W`, then `W'`. -/
theorem Erodes.append {W W' : List (Edge n)} {P P₁ P₂ : List (Finset (Fin n))} (h : Erodes W P P₁)
    (h' : Erodes W' P₁ P₂) : Erodes (W' ++ W) P P₂ := fun Q hQ => h' Q (h (cone W' Q) (by rwa [← GridWeak.cone_append]))

/-! ## Twirls of partitions and words -/

private theorem isoP_refines {P : List (Finset (Fin n))} (hP : ValidP P) (S : Finset (Fin n)) :
    ∀ B ∈ isoP P S, ∃ A ∈ P, B ⊆ A := by
  intro B hB
  rcases mem_isoP.1 hB with ⟨x, -, rfl⟩ | ⟨A, hA, rfl⟩
  · obtain ⟨A, hA, hxA⟩ := hP.2 x
    exact ⟨A, hA, Finset.singleton_subset_iff.2 hxA⟩
  · exact ⟨A, hA, Finset.sdiff_subset⟩

/-- The twirl of a partition absorbs an earlier twirl of a finer one. -/
private theorem partCE_absorb {P L : List (Finset (Fin n))} (hP : ValidP P) (hL : ValidP L)
    (h : ∀ B ∈ L, ∃ A ∈ P, B ⊆ A) (X : MatA) : partCE t α P (partCE t α L X) = partCE t α P X :=
  (isCondExp_partCE t α hL.1).comp_eq_of_comp_eq (isCondExp_partCE t α hP.1)
    (partCE_partCE_of_refines t α hP.1 h) X

private theorem pair_subset_of_mem {e : Edge n} {B : Finset (Fin n)} (h : e.1.1 ∈ B ∧ e.1.2 ∈ B) :
    ({e.1.1, e.1.2} : Finset (Fin n)) ⊆ B :=
  Finset.insert_subset h.1 (Finset.singleton_subset_iff.2 h.2)

/-- The blocks absorb the gates inside them. -/
private theorem partCE_chanList_inside {P : List (Finset (Fin n))} (hP : ValidP P) {A : List (Edge n)}
    (hA : ∀ e ∈ A, ∃ B ∈ P, e.1.1 ∈ B ∧ e.1.2 ∈ B) (X : MatA) :
    partCE t α P (chanList t 0 α A X) = partCE t α P X := by
  induction A generalizing X with
  | nil => rfl
  | cons e A ih =>
    obtain ⟨B, hB, he⟩ := hA e List.mem_cons_self
    rw [chanList_cons, ih (fun f hf => hA f (List.mem_cons_of_mem _ hf)), gateCE_eq_regionCE_pair]
    exact partCE_regionCE t α hP.1 hB (pair_subset_of_mem he) X

/-- Gates inside the blocks fix the image of the twirl of the partition. -/
private theorem chanList_partCE_inside {P : List (Finset (Fin n))} (hP : ValidP P) {A : List (Edge n)}
    (hA : ∀ e ∈ A, ∃ B ∈ P, e.1.1 ∈ B ∧ e.1.2 ∈ B) (X : MatA) :
    chanList t 0 α A (partCE t α P X) = partCE t α P X := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    obtain ⟨B, hB, he⟩ := hA e List.mem_cons_self
    rw [chanList_cons, gateCE_eq_regionCE_pair, regionCE_partCE t α hP.1 hB (pair_subset_of_mem he)]
    exact ih fun f hf => hA f (List.mem_cons_of_mem _ hf)

/-- If the twirl of every block of `Q` can be dropped before the word `W`, then the twirl of `Q` can be dropped. -/
private theorem partCE_drop_list {P : List (Finset (Fin n))} {W : List (Edge n)} {Q : List (Finset (Fin n))}
    (h : ∀ B ∈ Q, ∀ Z : MatA,
      partCE t α P (chanList t 0 α W (regionCE t 0 α B Z)) = partCE t α P (chanList t 0 α W Z)) (Z : MatA) :
    partCE t α P (chanList t 0 α W (partCE t α Q Z)) = partCE t α P (chanList t 0 α W Z) := by
  induction Q generalizing Z with
  | nil => rfl
  | cons B Q ih =>
    rw [siteTw_partCE_cons, ih (fun C hC => h C (List.mem_cons_of_mem _ hC)), h B List.mem_cons_self]

/-- The twirl of a single site can be dropped: the first gate at the site absorbs it, or else its block does. -/
private theorem partCE_drop_single {P : List (Finset (Fin n))} (hP : ValidP P) (W : List (Edge n)) (x : Fin n)
    (Z : MatA) :
    partCE t α P (chanList t 0 α W (regionCE t 0 α {x} Z)) = partCE t α P (chanList t 0 α W Z) := by
  induction W generalizing Z with
  | nil =>
    obtain ⟨B, hB, hxB⟩ := hP.2 x
    exact partCE_regionCE t α hP.1 hB (Finset.singleton_subset_iff.2 hxB) Z
  | cons e W ih =>
    rw [chanList_cons, chanList_cons, gateCE_eq_regionCE_pair]
    by_cases hx : x ∈ ({e.1.1, e.1.2} : Finset (Fin n))
    · rw [regionCE_regionCE_of_subset' α t 0 (Finset.singleton_subset_iff.2 hx)]
    · have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t 0 α (Finset.disjoint_singleton_right.2 hx)) Z
      simp only [LinearMap.comp_apply] at hc
      rw [hc, ih]

private theorem notMem_of_coneOut {c : List (Edge n)} {U : Finset (Fin n)} {e : Edge n} (h : e ∈ coneOut c U) :
    e.1.1 ∉ U ∧ e.1.2 ∉ U := by
  induction c generalizing U with
  | nil => exact absurd h List.not_mem_nil
  | cons f c ih =>
    by_cases hf : f.1.1 ∈ U ∨ f.1.2 ∈ U
    · rw [coneOut, ite_eq_left hf] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨fun h' => h1 (mem_lcStep.2 (Or.inl h')), fun h' => h2 (mem_lcStep.2 (Or.inl h'))⟩
    · rw [coneOut, ite_eq_right hf] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]
        exact not_or.1 hf
      · exact ih h

/-- The twirl of a set whose cone is inside a block can be dropped. -/
private theorem partCE_drop_block {P : List (Finset (Fin n))} (hP : ValidP P) {W : List (Edge n)}
    {A B : Finset (Fin n)} (hA : A ∈ P) (hB : cone W B ⊆ A) (Z : MatA) :
    partCE t α P (chanList t 0 α W (regionCE t 0 α B Z)) = partCE t α P (chanList t 0 α W Z) := by
  have hin : ∀ e ∈ coneIn W B, ∃ C ∈ P, e.1.1 ∈ C ∧ e.1.2 ∈ C := fun e he =>
    ⟨A, hA, hB (coneIn_subset_cone he).1, hB (coneIn_subset_cone he).2⟩
  have hout : ∀ e ∈ coneOut W B, Disjoint B ({e.1.1, e.1.2} : Finset (Fin n)) := fun e he => by
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact notMem_of_coneOut he
  have h1 : ∀ X : MatA, partCE t α P (chanList t 0 α W X) = partCE t α P (chanList t 0 α (coneOut W B) X) := by
    intro X
    rw [chanList_cone_split t α W B, chanList_append, partCE_chanList_inside t α hP hin]
  rw [h1, h1, BrickWalls.chanList_regionCE_comm hout]
  exact partCE_regionCE t α hP.1 hA ((GridWeak.subset_cone W B).trans hB) _

/-- Before a word one can twirl the blocks without their loose sites, and the loose sites one by one. -/
private theorem partCE_chanList_isoP {P : List (Finset (Fin n))} (hP : ValidP P) (W : List (Edge n)) (Z : MatA) :
    partCE t α P (chanList t 0 α W (partCE t α (isoP P (looseSet W P)) Z)) =
      partCE t α P (chanList t 0 α W Z) := by
  refine partCE_drop_list t α (fun B hB Z => ?_) Z
  rcases mem_isoP.1 hB with ⟨x, -, rfl⟩ | ⟨A, hA, rfl⟩
  · exact partCE_drop_single t α hP W x Z
  · refine partCE_drop_block t α hP hA ?_ Z
    rw [cone_eq_biUnion]
    refine Finset.biUnion_subset.2 fun x hx => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨A', hA', hs⟩ : ∃ A' ∈ P, cone W {x} ⊆ A' := by
      by_contra h
      exact h2 (mem_looseSet.2 fun A' hA' hs => h ⟨A', hA', hs⟩)
    have hx' : x ∈ A' := hs (GridWeak.subset_cone W {x} (Finset.mem_singleton_self x))
    rwa [block_eq_of_mem hP hA' hA hx' h1] at hs

/-- Smaller blocks do not decrease the squared norm. -/
theorem procK_le_isoP {P : List (Finset (Fin n))} (hP : ValidP P)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l : List (Edge n)) (S : Finset (Fin n)) :
    procK t α Y l P ≤ procK t α Y l (isoP P S) := by
  have h := hsN_map_le (isCondExp_partCE t α hP.1) (partCE t α (isoP P S) (chanList t 0 α l Y))
  rw [partCE_absorb t α hP (validP_isoP hP S) (isoP_refines hP S)] at h
  exact h

/-- Gates inside one block do not increase the squared norm. -/
theorem procK_inside_le {P : List (Finset (Fin n))} (hP : ValidP P)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l : List (Edge n)) {A : List (Edge n)} {B : Finset (Fin n)}
    (hB : B ∈ P) (hA : ∀ e ∈ A, e.1.1 ∈ B ∧ e.1.2 ∈ B) : procK t α Y (l ++ A) P ≤ procK t α Y l P := by
  refine le_of_eq ?_
  unfold procK
  rw [chanList_append, partCE_chanList_inside t α hP fun e he => ⟨B, hB, hA e he⟩]

/-- **A word can be dropped at the cost of its loose sites.** A set whose cone is inside a block commutes with the gates
that do not touch the cone, and the block absorbs the others. -/
theorem procK_erode_le {P : List (Finset (Fin n))} (hP : ValidP P)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l W : List (Edge n)) :
    procK t α Y (l ++ W) P ≤ procK t α Y l (isoP P (looseSet W P)) := by
  unfold procK
  rw [chanList_append, ← partCE_chanList_isoP t α hP W (chanList t 0 α l Y)]
  exact (hsN_map_le (isCondExp_partCE t α hP.1) _).trans (hsN_chanList_le_hsN α W _)

private theorem joinP_coarsens (P : List (Finset (Fin n))) (S : Finset (Fin n)) :
    ∀ B ∈ P, ∃ A ∈ joinP P S, B ⊆ A := fun B hB => erodes_joinP [] P S B ⟨B, hB, Finset.Subset.refl B⟩

/-- **Any partition.** With weight `1 - δ` the blocks that meet `S` are joined. -/
theorem procK_join_le {P : List (Finset (Fin n))} (hP : ValidP P)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l : List (Edge n)) {A : List (Edge n)} {S : Finset (Fin n)}
    (hA : ∀ e ∈ A, e.1.1 ∈ S ∧ e.1.2 ∈ S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, partCE t α P V = V →
      partCE t α (joinP P S) V = 0 → hsN (chanList t 0 α A.reverse V) ≤ δ * hsN V) :
    procK t α Y (l ++ A) P ≤
      (1 - δ) * procK t α Y l (joinP P S) + δ * procK t α Y l (isoP P (looseSet A P)) := by
  have hJ := validP_joinP hP S
  have hI := validP_isoP hP (looseSet A P)
  obtain ⟨B, hB, hSB⟩ := exists_subset_joinP hP S
  have hin : ∀ e ∈ A, ∃ B ∈ joinP P S, e.1.1 ∈ B ∧ e.1.2 ∈ B := fun e he =>
    ⟨B, hB, hSB (hA e he).1, hSB (hA e he).2⟩
  have hIJ : ∀ C ∈ isoP P (looseSet A P), ∃ B ∈ joinP P S, C ⊆ B := fun C hC => by
    obtain ⟨C', hC', h1⟩ := isoP_refines hP _ C hC
    obtain ⟨B, hB, h2⟩ := joinP_coarsens P S C' hC'
    exact ⟨B, hB, h1.trans h2⟩
  have h := BrickWalls.hsN_le_mix (M := chanList t 0 α A) (M' := chanList t 0 α A.reverse)
    (isCondExp_partCE t α hP.1) (isCondExp_partCE t α hJ.1) (isCondExp_partCE t α hI.1)
    (fun X Y => hsRe_chanList t α A X Y) (partCE_partCE_of_refines t α hJ.1 (joinP_coarsens P S))
    (chanList_partCE_inside t α hJ hin) (partCE_chanList_inside t α hJ hin)
    (partCE_partCE_of_refines t α hJ.1 hIJ) (partCE_chanList_isoP t α hP A) hδ hgap (chanList t 0 α l Y)
  unfold procK
  rw [chanList_append]
  exact h

/-- **A block `G` and single sites `S`.** The gates of `A` are on `N ⊆ S ∪ G`. -/
theorem procK_jump_le {P : List (Finset (Fin n))} (hP : ValidP P)
    (Y : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) (l : List (Edge n)) {A : List (Edge n)}
    {S G N : Finset (Fin n)} (hG : G ∈ P) (hS : ∀ x ∈ S, {x} ∈ P) (hSG : Disjoint S G) (hSN : S ⊆ N) (hN : N ⊆ S ∪ G)
    (hA : ∀ e ∈ A, e.1.1 ∈ N ∧ e.1.2 ∈ N) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ, regionCE t 0 α G V = V →
      regionCE t 0 α (S ∪ G) V = 0 → hsN (chanList t 0 α A.reverse V) ≤ δ * hsN V) :
    procK t α Y (l ++ A) P ≤ (1 - δ) * procK t α Y l (glueP P (S ∪ G)) + δ * procK t α Y l (isoP P N) := by
  have _ := hSG
  have _ := hSN
  have hJ := validP_glueP hP (S ∪ G)
  have hI := validP_isoP hP N
  -- every block is inside `S ∪ G` or away from it
  have hblk : ∀ B ∈ P, B ⊆ S ∪ G ∨ Disjoint B (S ∪ G) := by
    intro B hB
    by_cases h : Disjoint B (S ∪ G)
    · exact Or.inr h
    · left
      obtain ⟨x, hxB, hx⟩ := Finset.not_disjoint_iff.1 h
      rcases Finset.mem_union.1 hx with hx | hx
      · rw [block_eq_of_mem hP hB (hS x hx) hxB (Finset.mem_singleton_self x)]
        exact Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hx)
      · rw [block_eq_of_mem hP hB hG hxB hx]
        exact Finset.subset_union_right
  have hPJ : ∀ B ∈ P, ∃ C ∈ glueP P (S ∪ G), B ⊆ C := fun B hB => by
    rcases hblk B hB with h | h
    · exact ⟨S ∪ G, mem_glueP.2 (Or.inl rfl), h⟩
    · exact ⟨B \ (S ∪ G), mem_glueP.2 (Or.inr ⟨B, hB, rfl⟩), fun x hx =>
        Finset.mem_sdiff.2 ⟨hx, Finset.disjoint_left.1 h hx⟩⟩
  have hin : ∀ e ∈ A, ∃ B ∈ glueP P (S ∪ G), e.1.1 ∈ B ∧ e.1.2 ∈ B := fun e he =>
    ⟨S ∪ G, mem_glueP.2 (Or.inl rfl), hN (hA e he).1, hN (hA e he).2⟩
  have hIJ : ∀ C ∈ isoP P N, ∃ B ∈ glueP P (S ∪ G), C ⊆ B := fun C hC => by
    obtain ⟨C', hC', h1⟩ := isoP_refines hP _ C hC
    obtain ⟨B, hB, h2⟩ := hPJ C' hC'
    exact ⟨B, hB, h1.trans h2⟩
  have hdrop : ∀ X : MatA, partCE t α P (chanList t 0 α A (partCE t α (isoP P N) X)) =
      partCE t α P (chanList t 0 α A X) := partCE_drop_list t α fun B hB Z => by
    rcases mem_isoP.1 hB with ⟨x, -, rfl⟩ | ⟨C, hC, rfl⟩
    · exact partCE_drop_single t α hP A x Z
    · have hd : ∀ e ∈ A, Disjoint (C \ N) ({e.1.1, e.1.2} : Finset (Fin n)) := fun e he =>
        Finset.disjoint_of_subset_right (pair_subset_of_mem (hA e he)) Finset.sdiff_disjoint
      rw [BrickWalls.chanList_regionCE_comm hd]
      exact partCE_regionCE t α hP.1 hC Finset.sdiff_subset _
  have hgap' : ∀ V : MatA, partCE t α P V = V → partCE t α (glueP P (S ∪ G)) V = 0 →
      hsN (chanList t 0 α A.reverse V) ≤ δ * hsN V := by
    intro V hV h0
    refine hgap V (regionCE_eq_self_of_partCE t α hP hV hG (Finset.Subset.refl G)) ?_
    have hfix : partCE t α (P.map (· \ (S ∪ G))) V = V := BrickWalls.partCE_eq_self t α fun B hB => by
      obtain ⟨C, hC, hCB⟩ := mem_map_sdiff.1 hB
      rw [hCB]
      exact regionCE_eq_self_of_partCE t α hP hV hC Finset.sdiff_subset
    have hd : ∀ B ∈ P.map (· \ (S ∪ G)), Disjoint (S ∪ G) B := fun B hB => by
      obtain ⟨C, -, hCB⟩ := mem_map_sdiff.1 hB
      rw [hCB]
      exact Finset.disjoint_sdiff
    unfold glueP at h0
    rw [siteTw_partCE_cons, siteTw_regionCE_partCE_comm t α hd, hfix] at h0
    exact h0
  have h := BrickWalls.hsN_le_mix (M := chanList t 0 α A) (M' := chanList t 0 α A.reverse)
    (isCondExp_partCE t α hP.1) (isCondExp_partCE t α hJ.1) (isCondExp_partCE t α hI.1)
    (fun X Y => hsRe_chanList t α A X Y) (partCE_partCE_of_refines t α hJ.1 hPJ)
    (chanList_partCE_inside t α hJ hin) (partCE_chanList_inside t α hJ hin)
    (partCE_partCE_of_refines t α hJ.1 hIJ) hdrop hδ hgap' (chanList t 0 α l Y)
  unfold procK
  rw [chanList_append]
  exact h

end General

variable {q L D : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-! ## Connected sets -/

/-- If a part `A` of a box is closed under steps inside the box, then no point of `A` reaches a point outside `A`. -/
private theorem conn_box_aux {z : Fin (L ^ D)} {ρ : ℕ} {A : Finset (Fin (L ^ D))} (hA : A ⊆ box z ρ)
    {b : Fin (L ^ D)} (hb : b ∈ box z ρ) (hbA : b ∉ A)
    (hno : ∀ x ∈ A, ∀ y ∈ box z ρ, gridDAdj L D x y → y ∈ A) :
    ∀ (m : ℕ) (a : Fin (L ^ D)), a ∈ A → ∑ i, (dg a i - dg b i + (dg b i - dg a i)) ≤ m → False := by
  have hne : ∀ a ∈ A, ¬ ∀ i, dg a i = dg b i := fun a ha h => hbA (by rw [← GridWeak.dg_ext h]; exact ha)
  intro m
  induction m with
  | zero =>
    intro a ha h
    refine hne a ha fun i => ?_
    have h2 : dg a i - dg b i + (dg b i - dg a i) = 0 :=
      Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h) i (Finset.mem_univ i)
    omega
  | succ m ih =>
    intro a ha h
    obtain ⟨i, hi⟩ := not_forall.1 (hne a ha)
    have ba := GridWeak.mem_box.1 (hA ha) i
    have bb := GridWeak.mem_box.1 hb i
    have lb := GridWeak.dg_lt b i
    have la := GridWeak.dg_lt a i
    -- one step of the coordinate `i` towards `b`
    obtain ⟨c, hcL, hc, hcz, hcb⟩ : ∃ c, c < L ∧ (dg a i + 1 = c ∨ c + 1 = dg a i) ∧
        (c ≤ dg z i + ρ ∧ dg z i ≤ c + ρ) ∧
        c - dg b i + (dg b i - c) < dg a i - dg b i + (dg b i - dg a i) := by
      rcases Nat.lt_or_gt_of_ne hi with h1 | h1
      · exact ⟨dg a i + 1, by omega, Or.inl rfl, by omega, by omega⟩
      · exact ⟨dg a i - 1, by omega, Or.inr (by omega), by omega, by omega⟩
    have e1 : dg (GridWeak.st a i c) i = c := GridWeak.dg_st_self a i hcL
    have e2 : ∀ j, j ≠ i → dg (GridWeak.st a i c) j = dg a j := fun j hj => GridWeak.dg_st_ne a hj c
    have hadj : gridDAdj L D a (GridWeak.st a i c) := by
      refine ⟨i, fun j hj => (e2 j hj).symm, ?_⟩
      rcases hc with hc | hc
      · exact Or.inl (hc.trans e1.symm)
      · exact Or.inr ((congrArg (fun s => s + 1) e1).trans hc)
    have hbox : GridWeak.st a i c ∈ box z ρ := GridWeak.mem_box.2 fun j => by
      by_cases hj : j = i
      · rw [hj, e1]
        exact hcz
      · rw [e2 j hj]
        exact GridWeak.mem_box.1 (hA ha) j
    refine ih _ (hno a ha _ hbox hadj) ?_
    have hlt : ∑ j, (dg (GridWeak.st a i c) j - dg b j + (dg b j - dg (GridWeak.st a i c) j)) <
        ∑ j, (dg a j - dg b j + (dg b j - dg a j)) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hj : j = i
        · rw [hj, e1]
          exact hcb.le
        · exact le_of_eq (by rw [e2 j hj])
      · rw [e1]
        exact hcb
    exact Nat.lt_succ_iff.1 (hlt.trans_le h)

theorem conn_box (z : Fin (L ^ D)) (ρ : ℕ) : Conn (box z ρ) := by
  intro A hA hA0 hne
  by_contra hno
  obtain ⟨a, ha⟩ := hA0
  obtain ⟨b, hb, hbA⟩ : ∃ b ∈ box z ρ, b ∉ A := by
    by_contra h
    exact hne (Finset.Subset.antisymm hA fun y hy => by_contra fun hyA => h ⟨y, hy, hyA⟩)
  exact conn_box_aux hA hb hbA (fun x hx y hy hxy => by_contra fun hyA => hno ⟨x, hx, y, hy, hyA, hxy⟩) _ a ha le_rfl

/-- A gate of the word that touches `U` is in the cone of `U`. -/
private theorem mem_coneIn_of_touch {n : ℕ} {c : List (Edge n)} {U : Finset (Fin n)} {e : Edge n} (he : e ∈ c)
    (h : e.1.1 ∈ U ∨ e.1.2 ∈ U) : e ∈ coneIn c U := by
  induction c generalizing U with
  | nil => exact absurd he List.not_mem_nil
  | cons f c ih =>
    by_cases hf : f.1.1 ∈ U ∨ f.1.2 ∈ U
    · rw [coneIn, ite_eq_left hf]
      rcases List.mem_cons.1 he with he | he
      · rw [he]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih he (h.imp (fun h' => mem_lcStep.2 (Or.inl h')) fun h' => mem_lcStep.2 (Or.inl h')))
    · rw [coneIn, ite_eq_right hf]
      rcases List.mem_cons.1 he with he | he
      · exact absurd (by rw [← he]; exact h) hf
      · exact ih he h

/-- If no gate of the cone is in conflict with `A`, then the whole cone is inside `A` or away from `A`, if `U` is. -/
private theorem cone_of_no_conflict {n : ℕ} {A : Finset (Fin n)} (c : List (Edge n)) (U : Finset (Fin n))
    (h : ∀ e ∈ coneIn c U, ¬ IsConflict A e) :
    (U ⊆ A → cone c U ⊆ A) ∧ (Disjoint U A → Disjoint (cone c U) A) := by
  induction c generalizing U with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | cons e c ih =>
    rw [GridWeak.cone_cons]
    by_cases he : e.1.1 ∈ U ∨ e.1.2 ∈ U
    · rw [coneIn, ite_eq_left he] at h
      have h0 := h e List.mem_cons_self
      have hiff : e.1.1 ∈ A ↔ e.1.2 ∈ A :=
        ⟨fun h1 => by_contra fun h2 => h0 (Or.inl ⟨h1, h2⟩), fun h2 => by_contra fun h1 => h0 (Or.inr ⟨h1, h2⟩)⟩
      obtain ⟨i1, i2⟩ := ih (lcStep e U) fun f hf => h f (List.mem_cons_of_mem _ hf)
      refine ⟨fun hU => i1 fun x hx => ?_, fun hU => i2 (Finset.disjoint_left.2 fun x hx hxA => ?_)⟩
      · have h1 : e.1.1 ∈ A := he.elim (fun h' => hU h') fun h' => hiff.2 (hU h')
        rcases mem_lcStep.1 hx with hx | ⟨-, hx | hx⟩
        · exact hU hx
        · rw [hx]
          exact h1
        · rw [hx]
          exact hiff.1 h1
      · have h1 : e.1.1 ∉ A := he.elim (fun h' => Finset.disjoint_left.1 hU h') fun h' h'' =>
          Finset.disjoint_left.1 hU h' (hiff.1 h'')
        rcases mem_lcStep.1 hx with hx | ⟨-, hx | hx⟩
        · exact Finset.disjoint_left.1 hU hx hxA
        · rw [hx] at hxA
          exact h1 hxA
        · rw [hx] at hxA
          exact h1 (hiff.2 hxA)
    · rw [coneIn, ite_eq_right he] at h
      rw [lcStep_neg he]
      exact ih U h

/-- The cone of a connected set along gates on edges of the grid that contain every edge. -/
private theorem conn_cone_of_edges {c : List (Edge (L ^ D))} (h1 : ∀ e ∈ c, gridDAdj L D e.1.1 e.1.2)
    (h2 : ∀ x y, gridDAdj L D x y → ∃ e ∈ c, edgeSym e = s(x, y)) {U : Finset (Fin (L ^ D))} (hU : Conn U)
    (_hU0 : U.Nonempty) : Conn (cone c U) ∧
      ∀ A ⊆ cone c U, A.Nonempty → A ≠ cone c U → ∃ e ∈ coneIn c U, IsConflict A e := by
  have key : ∀ A ⊆ cone c U, A.Nonempty → A ≠ cone c U → ∃ e ∈ coneIn c U, IsConflict A e := by
    intro A hA hA0 hne
    by_contra hno
    obtain ⟨k1, k2⟩ := cone_of_no_conflict (A := A) c U fun e he hc => hno ⟨e, he, hc⟩
    by_cases hd : Disjoint U A
    · obtain ⟨a, ha⟩ := hA0
      exact Finset.disjoint_left.1 (k2 hd) (hA ha) ha
    by_cases hs : U ⊆ A
    · exact hne (Finset.Subset.antisymm hA (k1 hs))
    obtain ⟨u, hu, huA⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨x, hx, y, hy, hyA, hxy⟩ := hU (U ∩ A) Finset.inter_subset_left ⟨u, Finset.mem_inter.2 ⟨hu, huA⟩⟩
      fun h => hs (Finset.inter_eq_left.1 h)
    obtain ⟨hxU, hxA⟩ := Finset.mem_inter.1 hx
    have hyA' : y ∉ A := fun h => hyA (Finset.mem_inter.2 ⟨hy, h⟩)
    obtain ⟨e, he, hes⟩ := h2 x y hxy
    rcases GridWeak.ends_of_edgeSym hes with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hno ⟨e, mem_coneIn_of_touch he (Or.inl (by rw [e1]; exact hxU)),
        Or.inl ⟨by rw [e1]; exact hxA, by rw [e2]; exact hyA'⟩⟩
    · exact hno ⟨e, mem_coneIn_of_touch he (Or.inl (by rw [e1]; exact hy)),
        Or.inr ⟨by rw [e1]; exact hyA', by rw [e2]; exact hxA⟩⟩
  refine ⟨fun A hA hA0 hne => ?_, key⟩
  obtain ⟨e, he, hc⟩ := key A hA hA0 hne
  obtain ⟨k1, k2⟩ := coneIn_subset_cone he
  have hadj := h1 e (mem_of_mem_coneIn he)
  rcases hc with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨e.1.1, h3, e.1.2, k2, h4, hadj⟩
  · exact ⟨e.1.2, h4, e.1.1, k1, h3, GridD.gridDAdj_symm hadj⟩

/-- The cone of a connected set along one period is connected, and the gates in the cone join it. -/
theorem conn_cone_period {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a : ℕ) {U : Finset (Fin (L ^ D))}
    (hU : Conn U) (hU0 : U.Nonempty) : Conn (cone (slab L D σ (2 * D * a) (2 * D)) U) ∧
      ∀ A ⊆ cone (slab L D σ (2 * D * a) (2 * D)) U, A.Nonempty → A ≠ cone (slab L D σ (2 * D * a) (2 * D)) U →
        ∃ e ∈ coneIn (slab L D σ (2 * D * a) (2 * D)) U, IsConflict A e := by
  refine conn_cone_of_edges (fun e he => ?_) (fun x y hxy => exists_mem_period hσ a hxy) hU hU0
  unfold slab at he
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 he
  exact GridDBrick.gridDAdj_of_mem_brickLayer hs

/-- The last period of `v + 1` periods. -/
private theorem slab_periods_succ (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (a v : ℕ) :
    slab L D σ (2 * D * a) (2 * D * (v + 1)) =
      slab L D σ (2 * D * a) (2 * D * v) ++ slab L D σ (2 * D * (a + v)) (2 * D) := by
  unfold slab
  rw [show 2 * D * (v + 1) = 2 * D * v + 2 * D by ring, show 2 * D * (a + v) = 2 * D * a + 2 * D * v by ring,
    ← List.range'_append_1, List.flatMap_append]

private theorem slab_periods_zero (L D : ℕ) (σ : ℕ → Fin D × Fin 2) (a : ℕ) :
    slab L D σ (2 * D * a) (2 * D * 0) = [] := by
  rw [Nat.mul_zero]
  rfl

/-- The cone of a connected set along whole periods is connected. -/
private theorem conn_cone_periods {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (a : ℕ) {U : Finset (Fin (L ^ D))}
    (hU : Conn U) (hU0 : U.Nonempty) (v : ℕ) : Conn (cone (slab L D σ (2 * D * a) (2 * D * v)) U) ∧
      (cone (slab L D σ (2 * D * a) (2 * D * v)) U).Nonempty := by
  induction v with
  | zero =>
    rw [slab_periods_zero]
    exact ⟨hU, hU0⟩
  | succ v ih =>
    rw [slab_periods_succ, GridWeak.cone_append]
    exact ⟨(conn_cone_period hσ (a + v) ih.1 ih.2).1, ih.2.mono (GridWeak.subset_cone _ _)⟩

/-- **`v` periods in the cone of a connected set.** Read from the last period to the first one: each of them joins all blocks
at its cone, except with weight `r`, and after a success the earlier periods are inside one block. A set whose cone along
these gates was inside a block of `P` is inside a block at the end, in every case. -/
theorem procK_periods_le (hq : 2 ≤ q) {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (Y : Matrix (PReg (L ^ D) q t 0 × α) (PReg (L ^ D) q t 0 × α) ℂ) (l : List (Edge (L ^ D))) (a v : ℕ)
    {U : Finset (Fin (L ^ D))} (hU : Conn U) (hU0 : U.Nonempty) {P : List (Finset (Fin (L ^ D)))} (hP : ValidP P)
    {M N : ℝ}
    (hM : ∀ P', ValidP P' → Erodes (coneIn (slab L D σ (2 * D * a) (2 * D * v)) U) P P' → (∃ A ∈ P', U ⊆ A) →
      procK t α Y l P' ≤ M)
    (hN : ∀ P', ValidP P' → Erodes (coneIn (slab L D σ (2 * D * a) (2 * D * v)) U) P P' → procK t α Y l P' ≤ N) :
    procK t α Y (l ++ coneIn (slab L D σ (2 * D * a) (2 * D * v)) U) P ≤ (1 - eta q ^ v) * M + eta q ^ v * N := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hr0 : 0 ≤ eta (q : ℝ) := (zero_lt_eta hq1).le
  have hr1 : eta (q : ℝ) ≤ 1 := eta_le_one hq1
  induction v generalizing P with
  | zero =>
    have h := hN P hP
    rw [slab_periods_zero] at h ⊢
    have h1 : procK t α Y l P ≤ N := h (erodes_nil P)
    have h2 : coneIn ([] : List (Edge (L ^ D))) U = [] := rfl
    rw [h2, List.append_nil, pow_zero, sub_self, zero_mul, zero_add, one_mul]
    exact h1
  | succ v ih =>
    obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = coneIn (slab L D σ (2 * D * a) (2 * D * v)) U := ⟨_, rfl⟩
    obtain ⟨U₁, hU₁⟩ : ∃ U₁, U₁ = cone (slab L D σ (2 * D * a) (2 * D * v)) U := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = slab L D σ (2 * D * (a + v)) (2 * D) := ⟨_, rfl⟩
    have e : coneIn (slab L D σ (2 * D * a) (2 * D * (v + 1))) U = W₁ ++ coneIn c₂ U₁ := by
      rw [slab_periods_succ, coneIn_append, ← hW₁, ← hU₁, ← hc₂]
    rw [e] at hM hN ⊢
    rw [← hW₁] at ih
    have hconn : Conn U₁ ∧ U₁.Nonempty := by
      rw [hU₁]
      exact conn_cone_periods hσ a hU hU0 v
    have hconf : ∀ A ⊆ cone c₂ U₁, A.Nonempty → A ≠ cone c₂ U₁ → ∃ e ∈ coneIn c₂ U₁, IsConflict A e := by
      rw [hc₂]
      exact (conn_cone_period hσ (a + v) hconn.1 hconn.2).2
    have hUU₁ : U ⊆ U₁ := by
      rw [hU₁]
      exact GridWeak.subset_cone _ _
    have hW₁U : ∀ e ∈ W₁, e.1.1 ∈ U₁ ∧ e.1.2 ∈ U₁ := by
      rw [hW₁, hU₁]
      exact fun e he => coneIn_subset_cone he
    have h1 := procK_join_le t α hP Y (l ++ W₁) (A := coneIn c₂ U₁) (S := cone c₂ U₁)
      (fun e he => coneIn_subset_cone he) hr0 fun V hV h0 =>
        hsN_partition_window t α hq hP (S := cone c₂ U₁) (W := (coneIn c₂ U₁).reverse)
          (fun e he => coneIn_subset_cone (List.mem_reverse.1 he))
          (fun A hA hA0 hne => by
            obtain ⟨e, he, hc⟩ := hconf A hA hA0 hne
            exact ⟨e, List.mem_reverse.2 he, hc⟩) hV h0
    -- the blocks at the last cone are joined: the earlier gates are inside one block
    have h2 : procK t α Y (l ++ W₁) (joinP P (cone c₂ U₁)) ≤ M := by
      have hJ := validP_joinP hP (cone c₂ U₁)
      obtain ⟨B, hB, hSB⟩ := exists_subset_joinP hP (cone c₂ U₁)
      have hUB : U₁ ⊆ B := (GridWeak.subset_cone c₂ U₁).trans hSB
      exact (procK_inside_le t α hJ Y l hB fun e he => ⟨hUB (hW₁U e he).1, hUB (hW₁U e he).2⟩).trans
        (hM _ hJ (erodes_joinP _ P _) ⟨B, hB, hUU₁.trans hUB⟩)
    -- the other case: `v` periods from the smaller blocks
    have h3 : procK t α Y (l ++ W₁) (isoP P (looseSet (coneIn c₂ U₁) P)) ≤
        (1 - eta (q : ℝ) ^ v) * M + eta (q : ℝ) ^ v * N :=
      ih (validP_isoP hP _) (fun P' hP' h hU' => hM P' hP' ((erodes_looseSet (coneIn c₂ U₁) P).append h) hU')
        fun P' hP' h => hN P' hP' ((erodes_looseSet (coneIn c₂ U₁) P).append h)
    rw [← List.append_assoc]
    refine (h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hr1))
      (mul_le_mul_of_nonneg_left h3 hr0))).trans (le_of_eq ?_)
    ring

end StrongKDesign.GridK

end
