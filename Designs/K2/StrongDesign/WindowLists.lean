import StrongDesign.DepthStatement

/-!
# Windows as lists, voter-kernel rows, every site touched

General lemmas about schedules with windows (formerly in the two-dimensional grid proof, now `Architectures/Grid/`).
The namespace `StrongDesign.Grid` is kept from there.

## Main results

* `StrongDesign.Grid.HW`: the list form of `HasWindows` (`l = W₀ B₁ W₁ ⋯ B_R W_R` with every `B_k` satisfying `P`);
  `HW_succ`, `HW_append`, `HW_reverse`: peeling off a window, appending one, reversing the list.
* `StrongDesign.Grid.ofFn_rev`: `List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse`.
* `StrongDesign.Grid.voterKernel_row_sum`: the rows of the voter kernel sum to `1`;
  `StrongDesign.Grid.alphaAt_eq_alphaFrom`: `alphaAt q S y = alphaFrom q S {y}`.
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

/-! ## Voter kernel rows -/

theorem voterGate_sum {n : ℕ} (q : ℕ) (e : Edge n) (D : Finset (Fin n)) :
    ∑ D', voterGate q e D D' = 1 := by
  unfold voterGate
  split_ifs with hc
  · set a : Finset (Fin n) := insert e.1.1 (insert e.1.2 D) with ha
    set b : Finset (Fin n) := (D.erase e.1.1).erase e.1.2 with hb
    have hab : a ≠ b := by
      intro h
      have h1 : e.1.1 ∈ a := by simp [ha]
      rw [h] at h1
      simp [hb] at h1
    have : ∀ D' : Finset (Fin n), (if D' = a then coefP q else if D' = b then 1 - coefP q else 0) =
        (if D' = a then coefP q else 0) + (if D' = b then 1 - coefP q else 0) := by
      intro D'
      by_cases h1 : D' = a
      · simp [h1, hab]
      · simp [h1]
    simp_rw [this]
    rw [Finset.sum_add_distrib]
    simp
  · simp

theorem list_prod_row_sum {X : Type*} [Fintype X] [DecidableEq X] (l : List (Matrix X X ℝ))
    (h : ∀ m ∈ l, ∀ D, ∑ D', m D D' = 1) : ∀ D, ∑ D', l.prod D D' = 1 := by
  induction l with
  | nil => intro D; simp [Matrix.one_apply]
  | cons m l ih =>
    intro D
    simp only [List.prod_cons, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ D', l.prod k D' = 1 := ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    simp_rw [this, mul_one]
    exact h m List.mem_cons_self D

theorem voterKernel_row_sum {n M : ℕ} (q : ℕ) (S : Fin M → Edge n) (D : Finset (Fin n)) :
    ∑ D', voterKernel q S D D' = 1 := by
  unfold voterKernel
  refine list_prod_row_sum _ ?_ D
  intro m hm D
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
  exact voterGate_sum q _ D

theorem alphaAt_eq_alphaFrom {n M : ℕ} (q : ℕ) (S : Fin M → Edge n) (y : Fin n) :
    alphaAt q S y = alphaFrom q S {y} := by
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : y ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ y
    simp at this
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : Finset (Fin n) => Absorbed D)
    (fun D => voterKernel q S {y} D)
  have h2 : (Finset.univ.filter fun D : Finset (Fin n) => Absorbed D) = {∅, Finset.univ} := by
    ext D; rw [Finset.mem_filter]; simp [Absorbed]
  rw [h2, Finset.sum_pair hne, voterKernel_row_sum] at h1
  unfold alphaAt alphaFrom
  linarith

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
