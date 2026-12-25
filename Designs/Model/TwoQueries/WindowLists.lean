import Designs.Model.TwoQueries.WindowStatement

/-!
# Windows as lists, every site touched

General lemmas about schedules with windows, in the namespace `StrongDesign.Grid`.

## Main results

* `StrongDesign.Grid.HW`: the list form of `HasWindows` (`l = W₀ B₁ W₁ ⋯ B_R W_R` with every `B_k` satisfying `P`);
  `HW_succ`, `HW_append`, `HW_reverse`: peeling off a window, appending one, reversing the list.
* `StrongDesign.Grid.ofFn_rev`: `List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse`.
* `StrongDesign.Grid.everyTouched_of`: on `n ≥ 2` sites, one window (connected gate list) touches every site.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.Grid

/-! ## Windows: lists with `R` windows, reversal -/

/-- `l = W₀ B₁ W₁ ⋯ B_R W_R` with every `B_k` satisfying `P` (the list form of `HasWindows`). -/
def HW {α : Type*} (l : List α) (R : ℕ) (P : List α → Prop) : Prop :=
  ∃ (W : Fin (R + 1) → List α) (Bw : Fin R → List α), (∀ k, P (Bw k)) ∧
    l = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten

theorem HW_succ {α : Type*} {l : List α} {R : ℕ} {P : List α → Prop} :
    HW l (R + 1) P ↔ ∃ W B l', l = W ++ B ++ l' ∧ P B ∧ HW l' R P := by
  constructor
  · rintro ⟨W, Bw, hP, h⟩
    refine ⟨W 0, Bw 0, _, ?_, hP 0, fun k => W k.succ, fun k => Bw k.succ, fun k => hP _, rfl⟩
    rw [List.ofFn_succ] at h
    simpa [List.append_assoc] using h
  · rintro ⟨W0, B, l', rfl, hB, W', Bw', hP', rfl⟩
    refine ⟨Fin.cons W0 W', Fin.cons B Bw', ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hB
      · simpa using hP' k
    · rw [List.ofFn_succ]
      simp [List.append_assoc]

theorem HW_append {α : Type*} {P : List α → Prop} (B W : List α) (hB : P B) :
    ∀ (R : ℕ) (l : List α), HW l R P → HW (l ++ B ++ W) (R + 1) P
  | 0, l, _ => HW_succ.2 ⟨l, B, W, rfl, hB, fun _ => W, Fin.elim0, fun k => k.elim0, by simp⟩
  | R + 1, l, h => by
    obtain ⟨W0, B0, l', rfl, hB0, hl'⟩ := HW_succ.1 h
    refine HW_succ.2 ⟨W0, B0, l' ++ B ++ W, by simp [List.append_assoc], hB0, ?_⟩
    exact HW_append B W hB R l' hl'

theorem HW_reverse {α : Type*} {P : List α → Prop} (hP : ∀ B, P B → P B.reverse) :
    ∀ (R : ℕ) (l : List α), HW l R P → HW l.reverse R P
  | 0, l, h => by
    obtain ⟨W, Bw, _, rfl⟩ := h
    exact ⟨fun _ => (W 0).reverse, Fin.elim0, fun k => k.elim0, by simp⟩
  | R + 1, l, h => by
    obtain ⟨W0, B0, l', rfl, hB0, hl'⟩ := HW_succ.1 h
    have := HW_append B0.reverse W0.reverse (hP _ hB0) R _ (HW_reverse hP R l' hl')
    simpa [List.reverse_append, List.append_assoc] using this

theorem ofFn_rev {n : ℕ} {α : Type*} (f : Fin n → α) : List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_reverse]
  congr 1
  ext
  simp
  omega

/-! ## Every site is touched -/

theorem everyTouched_of {n M R : ℕ} (hn : 2 ≤ n) (S : Fin M → Edge n) (hR : 1 ≤ R)
    (h : HasWindows S R IsWindow) : EveryTouched S := by
  obtain ⟨W, Bw, hP, hS⟩ := h
  intro k
  have hconn := hP ⟨0, hR⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ k := by
    by_cases h0 : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨p⟩ := hconn.preconnected k v
  cases p with
  | nil => exact absurd rfl hv.symm
  | cons hadj _ =>
    have hadj' := hadj
    unfold gateGraph at hadj'
    rw [SimpleGraph.fromEdgeSet_adj] at hadj'
    obtain ⟨e, he, hs⟩ := hadj'.1
    have hk : k = e.1.1 ∨ k = e.1.2 := by
      have : k ∈ edgeSym e := by rw [← hs]; exact Sym2.mem_mk_left _ _
      simpa [edgeSym] using this
    have hmem : e ∈ List.ofFn S := by
      rw [hS]
      refine List.mem_append_right _ (List.mem_flatten.2 ⟨Bw ⟨0, hR⟩ ++ W (Fin.succ ⟨0, hR⟩), ?_, ?_⟩)
      · exact List.mem_ofFn.2 ⟨⟨0, hR⟩, rfl⟩
      · exact List.mem_append_left _ he
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 hmem
    exact ⟨i, by rw [hi]; exact hk.imp Eq.symm Eq.symm⟩

end StrongDesign.Grid
