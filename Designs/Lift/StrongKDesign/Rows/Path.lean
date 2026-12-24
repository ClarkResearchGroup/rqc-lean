import StrongDesign.ProofMeasurable
import StrongKDesign.ArbProof
import StrongKDesign.Bridge2
import StrongKDesign.Sandwich.Assembly3
import StrongKDesign.Rows.Statement

/-!
# Strong `k`-designs: the path/cycle row

The `k = 2` input of the path/cycle row for `arbWindowsK` (`StrongKDesign/NoOS.lean`) with the window type
`IsGSweep g`: `strongDesignUniversalMeas` (the block criterion with connected windows, in measurable error), turned
into strong 2-error and `m` by `sErrLe_two_of_measErrLe` and `mErrLe_of_measErrLe` (`StrongKDesign/Bridge2.lean`). The
staircase on the path is a `1`-sweep. The row statements themselves (`pathRowK`, `pathStairK`) are in
`Misc/StrongKDesign/Rows/Proof.lean`.

## Main results

* `stair_isGSweep`: the staircase on the path is a `1`-sweep; `hasWindowsL_replicate`: `R` copies of a window are
  `R` windows.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The staircase -/

theorem stair_isWindow {n : ℕ} (hn : 2 ≤ n) : IsWindow (stair n) := by
  have hadj : ∀ i (h : i + 1 < n), (gateGraph (stair n)).Adj ⟨i, by omega⟩ ⟨i + 1, h⟩ := by
    intro i h
    rw [gateGraph, SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨stairGate n ⟨i, by omega⟩, List.mem_ofFn.2 ⟨_, rfl⟩, rfl⟩, ?_⟩
    simp [Fin.ext_iff]
  have hreach : ∀ i (h : i < n), (gateGraph (stair n)).Reachable ⟨0, by omega⟩ ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; rfl
    | succ i ih => intro h; exact (ih (by omega)).trans (hadj i h).reachable
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun u v => (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩

theorem stair_get {n : ℕ} (j : Fin (stair n).length) :
    ((stair n).get j).1.1.1 = j.1 ∧ ((stair n).get j).1.2.1 = j.1 + 1 := by
  have h : (stair n).get j = stairGate n (Fin.cast (List.length_ofFn) j) := List.get_ofFn _ _
  rw [h]
  exact ⟨rfl, rfl⟩

theorem stair_isGSweep {n : ℕ} (hn : 2 ≤ n) : IsGSweep 1 (stair n) := by
  refine ⟨stair_isWindow hn, fun i => ⟨?_, ?_⟩⟩ <;> refine Finset.card_le_one.2 fun a ha b hb => ?_ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Touches, Fin.ext_iff, Fin.lt_def,
      (stair_get i).1, (stair_get i).2, (stair_get a).1, (stair_get a).2, (stair_get b).1, (stair_get b).2]
      at ha hb <;>
    ext <;> omega

theorem hasWindowsL_replicate {n : ℕ} {B : List (Edge n)} {P : List (Edge n) → Prop} (hB : P B) (R : ℕ) :
    HasWindowsL (List.replicate R B).flatten R P := by
  induction R with
  | zero => exact hasWindowsL_zero _ _
  | succ R ih => exact hasWindowsL_succ.2 ⟨[], B, _, hB, ih, by simp [List.replicate_succ]⟩

end StrongKDesign
