import StrongDesign.ProofMeasurable
import StrongKDesign.ArbProof
import StrongKDesign.Bridge2
import StrongKDesign.NoOS
import StrongKDesign.Rows.Statement

/-!
# Strong `k`-designs: the path/cycle row

Proof of `PathRowK` (`StrongKDesign/Rows/Statement.lean`) from `arbWindowsK` (`StrongKDesign/NoOS.lean`) with the window type `IsGSweep g`
and the `k = 2` input `strongDesignUniversalMeas` (TEX's Theorem 3a in measurable error), turned into strong
2-error and `m` by `sErrLe_two_of_measErrLe` and `mErrLe_of_measErrLe` (`StrongKDesign/Bridge2.lean`).

## Main results

* `sameTypeCount_nonneg`: `sameTypeCount n q ε ≥ 0` for `n ≥ 1`, `q ≥ 2`, `0 < ε ≤ 1`.
* `k2Windows_path`: `K2Windows n q (IsGSweep g) (pathR₂ n q)`.
* `pathRowK : PathRowK`.
* `stair_isGSweep`: the staircase on the path is a `1`-sweep; `hasWindowsL_replicate`: `R` copies of a window are
  `R` windows.
* `pathStairK : PathStairK`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

theorem sameTypeCount_nonneg {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ sameTypeCount n q ε := by
  unfold sameTypeCount
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    nlinarith
  have h2 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h3 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  positivity

theorem pathR₂_nonneg {n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ pathR₂ n q ε :=
  (sameTypeCount_nonneg hn hq hε0 hε1).trans (le_max_right _ _)

theorem k2Windows_path {n q g : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    K2Windows n q (IsGSweep g) (pathR₂ n q) := by
  intro ε' hε0 hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have h := strongDesignUniversalMeas n q M R S ε' hn hq hε0 hε1 (hasWindows_mono hS fun _ hB => hB.1)
    ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hR)
  exact ⟨sErrLe_two_of_measErrLe h, mErrLe_of_measErrLe h⟩

theorem pathRowK : PathRowK := by
  intro n q k g κ ε N η R M S hn hq hg hk hκ hε0 hε1 hMid hη hS hR
  obtain ⟨hE0, hE1⟩ := kEpsL_mem hκ hε0 hε1 hη
  exact arbWindowsK n q k g (IsGSweep g) (pathR₂ n q) κ ε N η R M S hn hq hg hk hκ hε0 hε1 hMid
    (k2Windows_path hn hq) (fun _ hB => hB) hη (pathR₂_nonneg (by omega) hq hE0 hE1) hS hR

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

theorem pathStairK : PathStairK := by
  intro n q k κ ε N η R M S hn hq hk hκ hε0 hε1 hMid hη hS hR
  refine pathRowK n q k 1 κ ε N η R M S hn hq le_rfl hk hκ hε0 hε1 hMid hη ?_ hR
  rw [hasWindows_iff, hS]
  exact hasWindowsL_replicate (stair_isGSweep hn) R

end StrongKDesign
