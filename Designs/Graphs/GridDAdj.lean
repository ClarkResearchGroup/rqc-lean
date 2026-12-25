import Designs.Graphs.GridDStatement

/-!
# Adjacency and windows of the `D`-dimensional grid

Basic facts about the grid of `Designs/Graphs/GridDStatement.lean`, used by the brickwork lemmas (`GridDBrick.lean`)
and by the brickwork `k`-design machinery of `StrongKDesign`. The edge isoperimetry and the headline depth bounds are
in `Designs/Strong/Additive/SecondMoments/Sweeps/Grid/`.

## Main results

* `StrongDesign.GridD.adjF`: adjacency on base-`L` digit vectors `Fin D → Fin L`; `StrongDesign.GridD.gridDAdj_iff`:
  `gridDAdj` is `adjF` on digits.
* `StrongDesign.GridD.isWindow_of_gridD`: a `D`-grid window is a window (its graph is connected).
* `StrongDesign.GridD.two_le_pow`: `2 ≤ L ^ D` for `1 ≤ D`, `2 ≤ L`.
-/

open Finset
open scoped Classical

noncomputable section

namespace StrongDesign.GridD

variable {D L : ℕ}

/-- Grid adjacency on `Fin D → Fin L`: all coordinates agree except one, which differs by `1`. -/
def adjF (x y : Fin D → Fin L) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ ((x i).1 + 1 = (y i).1 ∨ (y i).1 + 1 = (x i).1)

theorem adjF_symm {x y : Fin D → Fin L} (h : adjF x y) : adjF y x := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, fun j hj => (h1 j hj).symm, h2.symm⟩

theorem adjF_ne {x y : Fin D → Fin L} (h : adjF x y) : x ≠ y := by
  rintro rfl
  obtain ⟨i, _, h2 | h2⟩ := h <;> omega

/-! ## Transfer to `Fin (L ^ D)` -/

/-- The adjacency of `GridDStatement.lean` is `adjF` on base-`L` digits. -/
theorem gridDAdj_iff (x y : Fin (L ^ D)) :
    gridDAdj L D x y ↔ adjF (finFunctionFinEquiv.symm x) (finFunctionFinEquiv.symm y) := by
  simp only [gridDAdj, adjF, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]

theorem gridDAdj_symm {x y : Fin (L ^ D)} (h : gridDAdj L D x y) : gridDAdj L D y x :=
  (gridDAdj_iff y x).2 (adjF_symm ((gridDAdj_iff x y).1 h))

theorem gridDAdj_ne {x y : Fin (L ^ D)} (h : gridDAdj L D x y) : x ≠ y := by
  rintro rfl
  exact adjF_ne ((gridDAdj_iff x x).1 h) rfl

/-! ## `D`-grid windows are windows -/

theorem adj_gate {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) {x y : Fin (L ^ D)}
    (h : gridDAdj L D x y) : (gateGraph B).Adj x y := by
  unfold gateGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, gridDAdj_ne h⟩
  obtain ⟨e, he, hs⟩ := hB.2 x y h
  exact ⟨e, he, hs.symm⟩

theorem reach_zero (hL : 0 < L) {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) :
    ∀ k : ℕ, ∀ f : Fin D → Fin L, ∑ i, (f i).1 = k →
      (gateGraph B).Reachable (finFunctionFinEquiv f) (finFunctionFinEquiv fun _ => ⟨0, hL⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    by_cases h0 : ∀ i, (f i).1 = 0
    · have : f = fun _ => ⟨0, hL⟩ := funext fun i => Fin.ext (h0 i)
      rw [this]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      set g := Function.update f i ⟨(f i).1 - 1, by omega⟩ with hg
      have hadj : adjF f g :=
        ⟨i, fun j hj => by simp [hg, Function.update_of_ne hj], Or.inr (by simp [hg]; omega)⟩
      have hsum : ∑ j, (g j).1 + 1 = ∑ j, (f j).1 := by
        rw [← Finset.add_sum_erase _ (fun j => (g j).1) (mem_univ i),
          ← Finset.add_sum_erase _ (fun j => (f j).1) (mem_univ i)]
        have : ∑ j ∈ univ.erase i, (g j).1 = ∑ j ∈ univ.erase i, (f j).1 :=
          sum_congr rfl fun j hj => by simp [hg, Function.update_of_ne (ne_of_mem_erase hj)]
        rw [this]
        simp only [hg, Function.update_self]
        omega
      have hadj' : gridDAdj L D (finFunctionFinEquiv f) (finFunctionFinEquiv g) := by
        rw [gridDAdj_iff]; simpa using hadj
      exact (adj_gate hB hadj').reachable.trans (ih _ (by omega) g rfl)

theorem isWindow_of_gridD (hL : 0 < L) {B : List (Edge (L ^ D))} (hB : IsGridDWindow L D B) : IsWindow B :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨finFunctionFinEquiv fun _ => ⟨0, hL⟩, fun w => by
      have := reach_zero hL hB _ (finFunctionFinEquiv.symm w) rfl
      rw [Equiv.apply_symm_apply] at this
      exact this.symm⟩

theorem two_le_pow (hD : 1 ≤ D) (hL : 2 ≤ L) : 2 ≤ L ^ D :=
  hL.trans (le_self_pow (by omega) (by omega))

end StrongDesign.GridD
