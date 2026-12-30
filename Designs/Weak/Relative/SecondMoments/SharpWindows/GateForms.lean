import Batteries.Tactic.OpenPrivate
import Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
import Designs.Weak.Relative.SecondMoments.CrossingRate

/-!
# One gate on a signed partition: products over the parts, and counting

The process on signed partitions is that of `Designs/Weak/Relative/SecondMoments/SignChain/JointBlocks.lean`. A gate
between two parts `a`, `b` merges them, or moves one of its two sites to the part of the other.

## Main definitions

* `labelProd f X`: the product over the labels `k` of `f (sign of k) (sites of k)`. The weight `SLab.h` and the swap
  functions of `SwapFunctions.lean` have this form.
* `comps L X`: the number of components of the graph whose vertices are the parts of `X` and whose edges are the gates
  of `L`.

## Main results

* `gate_forms`: `labelProd f` of the state before the gate, of the merge and of the two moves, split into the factors of
  the two parts and a common rest.
* `comps_merge`, `parts_comps_move_fst`, `parts_comps_move_snd`: how the number of parts and `comps` change at a gate.
* `comps_window`: gates that connect all sites leave one component.
-/

open private move_cases mergeList_le one_le_numLabels from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks
open private mergeList_eq_comp from Designs.Weak.Relative.SecondMoments.CrossingRate

open Finset

noncomputable section

namespace StrongDesign.SharpWindows

open BlockEquilibration

variable {n : ℕ}

/-! ## Products over the labels -/

/-- The product over the labels of a function of the sign and of the set of sites of the label. -/
def labelProd (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) : ℝ := ∏ k, f (X.t k) (X.fib k)

/-- The same product without the labels `a` and `b`. -/
def labelRest (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) (a b : Fin n) : ℝ :=
  ∏ k ∈ (univ.erase a).erase b, f (X.t k) (X.fib k)

theorem labelRest_comm (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) (a b : Fin n) :
    labelRest f X a b = labelRest f X b a := by
  unfold labelRest
  rw [Finset.erase_right_comm]

theorem labelProd_split (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) {a b : Fin n} (hab : a ≠ b) :
    labelProd f X = f (X.t a) (X.fib a) * f (X.t b) (X.fib b) * labelRest f X a b := by
  unfold labelProd labelRest
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase (univ.erase a) _ (mem_erase.2 ⟨hab.symm, mem_univ b⟩), mul_assoc]

theorem labelRest_merge (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) (a b : Fin n) :
    labelRest f (X.merge a b) a b = labelRest f X a b := by
  unfold labelRest
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_erase] at hk
  rw [SLab.merge_fib_other X hk.2.1 hk.1, SLab.merge_t_other X hk.2.1 hk.1]

theorem labelProd_merge (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) {a b : Fin n} (hab : a ≠ b) :
    labelProd f (X.merge a b) = f true ∅ * f (X.t a == X.t b) (X.fib a ∪ X.fib b) * labelRest f X a b := by
  rw [labelProd_split f _ hab, SLab.merge_fib_a X hab, SLab.merge_fib_b X hab, SLab.merge_t_a, SLab.merge_t_b X hab,
    labelRest_merge]

theorem labelProd_move (f : Bool → Finset (Fin n) → ℝ) (X : SLab n) {i c : Fin n} (hc : c ≠ X.l i) :
    labelProd f (X.move i c) = f (X.t (X.l i)) ((X.fib (X.l i)).erase i) * f (X.t c) (insert i (X.fib c)) *
      labelRest f X (X.l i) c := by
  have h : labelRest f (X.move i c) (X.l i) c = labelRest f X (X.l i) c := by
    unfold labelRest
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    rw [SLab.move_fib_other X hk.2.1 hk.1]
    rfl
  rw [labelProd_split f _ hc.symm, SLab.move_fib_old X hc, SLab.move_fib_new X hc, h]
  rfl

/-- **One gate.** The products over the labels before the gate, after the merge and after the two moves. `A` and `B` are
the two parts without the sites of the gate. -/
theorem gate_forms (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    ∃ A B : Finset (Fin n), e.1.1 ∉ A ∧ e.1.2 ∉ A ∧ e.1.1 ∉ B ∧ e.1.2 ∉ B ∧ Disjoint A B ∧
      X.fib (X.l e.1.1) = insert e.1.1 A ∧ X.fib (X.l e.1.2) = insert e.1.2 B ∧
      ∀ f : Bool → Finset (Fin n) → ℝ,
        labelProd f X = f (X.t (X.l e.1.1)) (insert e.1.1 A) * f (X.t (X.l e.1.2)) (insert e.1.2 B) *
          labelRest f X (X.l e.1.1) (X.l e.1.2) ∧
        labelProd f (X.merge (X.l e.1.1) (X.l e.1.2)) = f true ∅ *
          f (X.t (X.l e.1.1) == X.t (X.l e.1.2)) (insert e.1.1 (insert e.1.2 (A ∪ B))) *
          labelRest f X (X.l e.1.1) (X.l e.1.2) ∧
        labelProd f (X.move e.1.1 (X.l e.1.2)) = f (X.t (X.l e.1.1)) A *
          f (X.t (X.l e.1.2)) (insert e.1.1 (insert e.1.2 B)) * labelRest f X (X.l e.1.1) (X.l e.1.2) ∧
        labelProd f (X.move e.1.2 (X.l e.1.1)) = f (X.t (X.l e.1.2)) B *
          f (X.t (X.l e.1.1)) (insert e.1.1 (insert e.1.2 A)) * labelRest f X (X.l e.1.1) (X.l e.1.2) := by
  have hx : e.1.1 ∈ X.fib (X.l e.1.1) := SLab.mem_fib.2 rfl
  have hy : e.1.2 ∈ X.fib (X.l e.1.2) := SLab.mem_fib.2 rfl
  have hxb : e.1.1 ∉ X.fib (X.l e.1.2) := fun h => hab (SLab.mem_fib.1 h)
  have hya : e.1.2 ∉ X.fib (X.l e.1.1) := fun h => hab (SLab.mem_fib.1 h).symm
  have hdisj : Disjoint (X.fib (X.l e.1.1)) (X.fib (X.l e.1.2)) :=
    Finset.disjoint_left.2 fun s h1 h2 => hab ((SLab.mem_fib.1 h1).symm.trans (SLab.mem_fib.1 h2))
  have hA : insert e.1.1 ((X.fib (X.l e.1.1)).erase e.1.1) = X.fib (X.l e.1.1) := Finset.insert_erase hx
  have hB : insert e.1.2 ((X.fib (X.l e.1.2)).erase e.1.2) = X.fib (X.l e.1.2) := Finset.insert_erase hy
  refine ⟨(X.fib (X.l e.1.1)).erase e.1.1, (X.fib (X.l e.1.2)).erase e.1.2, by simp,
    fun h => hya (Finset.mem_of_mem_erase h), fun h => hxb (Finset.mem_of_mem_erase h), by simp,
    (hdisj.mono_left (Finset.erase_subset _ _)).mono_right (Finset.erase_subset _ _), hA.symm, hB.symm, fun f => ?_⟩
  have hU : insert e.1.1 (insert e.1.2 ((X.fib (X.l e.1.1)).erase e.1.1 ∪ (X.fib (X.l e.1.2)).erase e.1.2)) =
      X.fib (X.l e.1.1) ∪ X.fib (X.l e.1.2) := by
    rw [← Finset.union_insert, hB, ← Finset.insert_union, hA]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA, hB]
    exact labelProd_split f X hab
  · rw [hU]
    exact labelProd_merge f X hab
  · rw [hB]
    exact labelProd_move f X (Ne.symm hab)
  · rw [Finset.insert_comm, hA, labelRest_comm]
    exact labelProd_move f X hab

/-! ## Counting parts and components -/

/-- The number of components of the graph whose vertices are the parts of `X` and whose edges are the gates of `L`. -/
def comps (L : List (Edge n)) (X : SLab n) : ℕ := numLabels (mergeList L X.l)

theorem comps_nil (X : SLab n) : comps [] X = X.parts := rfl

theorem comps_cons_same (L : List (Edge n)) {X : SLab n} {e : Edge n} (h : X.l e.1.1 = X.l e.1.2) :
    comps (e :: L) X = comps L X := by
  have h1 : (fun i => if X.l i = X.l e.1.1 then X.l e.1.2 else X.l i) = X.l := by
    funext i
    split_ifs with h2
    · rw [h2, h]
    · rfl
  simp only [comps, mergeList, h1]

theorem comps_merge (L : List (Edge n)) (X : SLab n) (e : Edge n) :
    comps L (X.merge (X.l e.1.1) (X.l e.1.2)) = comps (e :: L) X := rfl

theorem comps_le_parts (L : List (Edge n)) (X : SLab n) : comps L X ≤ X.parts := mergeList_le L X.l

theorem one_le_comps (hn : 1 ≤ n) (L : List (Edge n)) (X : SLab n) : 1 ≤ comps L X := one_le_numLabels hn _

/-- A merge lowers the number of parts by one. -/
theorem parts_merge_edge (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    (X.merge (X.l e.1.1) (X.l e.1.2)).parts + 1 = X.parts := SLab.parts_merge X (toGate e) hab

/-- A move keeps the number of parts and adds at most one component, or it lowers the number of parts by one and adds no
component. -/
theorem parts_comps_move_fst (L : List (Edge n)) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    ((X.move e.1.1 (X.l e.1.2)).parts = X.parts ∧ comps L (X.move e.1.1 (X.l e.1.2)) ≤ comps (e :: L) X + 1) ∨
      ((X.move e.1.1 (X.l e.1.2)).parts + 1 = X.parts ∧ comps L (X.move e.1.1 (X.l e.1.2)) ≤ comps (e :: L) X) :=
  move_cases L (l := X.l) (l' := fun i => if X.l i = X.l e.1.1 then X.l e.1.2 else X.l i) hab (by
    intro s t
    grind)

theorem parts_comps_move_snd (L : List (Edge n)) (X : SLab n) (e : Edge n) (hab : X.l e.1.1 ≠ X.l e.1.2) :
    ((X.move e.1.2 (X.l e.1.1)).parts = X.parts ∧ comps L (X.move e.1.2 (X.l e.1.1)) ≤ comps (e :: L) X + 1) ∨
      ((X.move e.1.2 (X.l e.1.1)).parts + 1 = X.parts ∧ comps L (X.move e.1.2 (X.l e.1.1)) ≤ comps (e :: L) X) :=
  move_cases L (l := X.l) (l' := fun i => if X.l i = X.l e.1.1 then X.l e.1.2 else X.l i) (Ne.symm hab) (by
    intro s t
    grind)

/-- Gates that connect all sites leave one component. -/
theorem comps_window (hn : 1 ≤ n) {W : List (Edge n)} (hW : IsWindow W) (X : SLab n) : comps W X = 1 := by
  refine le_antisymm ?_ (one_le_comps hn W X)
  obtain ⟨φ, h1, h2⟩ := mergeList_eq_comp W X.l
  unfold comps numLabels
  refine card_le_one.2 fun a ha b hb => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.1 ha
  obtain ⟨j, _, rfl⟩ := mem_image.1 hb
  by_contra hij
  obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hW
    (V := univ.filter fun k => mergeList W X.l k = mergeList W X.l i) (by
      rintro (h | h)
      · exact notMem_empty i (h ▸ mem_filter.2 ⟨mem_univ i, rfl⟩)
      · exact hij ((mem_filter.1 (h ▸ mem_univ j)).2).symm)
  simp only [IsConflict, mem_filter, mem_univ, true_and, h1, h2 e he] at hc
  tauto

end StrongDesign.SharpWindows
