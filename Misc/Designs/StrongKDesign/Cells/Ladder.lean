import Designs.Strong.Additive.HigherMoments.Criteria.FromLevels
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Misc.Designs.StrongKDesign.NoOS
import Designs.Model.Windows
import Misc.Designs.StrongKDesign.ArbProof
import Misc.Designs.StrongKDesign.Interval
import Misc.Designs.StrongKDesign.LadderLemmas
import Misc.Designs.StrongKDesign.Sandwich.Assembly3
import Misc.Designs.StrongKDesign.LadderStatement
import Misc.Designs.StrongKDesign.Recursion

/-!
# The interval layout with the middle conclusion for a window class at one `θ`

`interval_gSweep`, `arb_blocks` and `arbWindowsK_ofOS` (`Misc/Designs/StrongKDesign/Interval.lean`,
`Misc/Designs/StrongKDesign/ArbProof.lean`) take the middle input as `MiddleGSweep n q k g N η`, for all `θ` and all `g`-sweeps.
The ladder uses it at the single value `θ = kTheta κ ε k` (`= ladder κ ε (k − 3) / 2`, `kTheta_eq`). This file restates
the three theorems with the middle input `MiddleWinAt n q k Pw (kTheta κ ε k) N η`
(`Designs/Model/MiddleWinStatement.lean`) for a window class `Pw`, with `N`, `η` numbers. `OneSidedSandwich` is
discharged by `oneSidedSandwich` as in `Misc/Designs/StrongKDesign/NoOS.lean`.

## Main declarations

* `interval_win`: the circuit `run B 0 (2k − 3)` has strong `k`-error `≤ ε` when every `L` block has strong 2-error
  `≤ ladder κ ε (k − 2)` and `m ≤ η`, and every `M` block has `N` windows in `Pw`;
* `arb_blocks_win`: the same for gate lists `X ++ B 0 ++ ⋯ ++ B (2k − 4) ++ Y`;
* `arbWindowsK_win`: a schedule with `R ≥ (k − 1)(R₂ ε_L + 1) + (k − 2) N` windows in `Pw`, where
  `ε_L = min (kEpsTwo κ ε k) η` and `K2Windows n q Pw R₂`, has strong `k`-error `≤ ε`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

section

open StrongDesign

variable {n q : ℕ}

/-- `kEpsTwo κ ε k ∈ (0, 1]`. -/
theorem kEpsTwo_mem {κ ε : ℝ} {k : ℕ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < kEpsTwo κ ε k ∧ kEpsTwo κ ε k ≤ 1 := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  rw [kEpsTwo_eq hκ0]
  exact ⟨ladder_pos (by linarith) hε0 _, ladder_le_one (by linarith) hε0.le hε1 _⟩

end

open StrongDesign

variable {n q : ℕ}

/-- `interval_gSweep` with the middle input `MiddleWinAt` at `θ = kTheta κ ε k`: each `L` block (even index) has
strong 2-error at most `ladder κ ε (k − 2)` and `m ≤ η`, and each `M` block (odd index) has `N` disjoint windows in
`Pw`. Then the circuit `run B 0 (2k − 3)` has strong `k`-error at most `ε`. -/
theorem interval_win {k : ℕ} (hk : 2 ≤ k) {κ ε : ℝ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {Pw : List (Edge n) → Prop} {N : ℕ} {η : ℝ} (hMid : MiddleWinAt n q k Pw (kTheta κ ε k) N η) (B : ℕ → Seg n)
    (hL : ∀ i, 2 * i < 2 * k - 3 → SErrLe (lawAvg (q := q) (B (2 * i)).2) 2 (ladder κ ε (k - 2)))
    (hLm : ∀ i, 2 * i < 2 * k - 3 → MErrLe (q := q) (B (2 * i)).2 η)
    (hM : ∀ i, 2 * i + 1 < 2 * k - 3 → HasWindows (B (2 * i + 1)).2 N Pw) :
    SErrLe (lawAvg (q := q) (run B 0 (2 * k - 3)).2) k ε := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  rw [kTheta_eq hκ0] at hMid
  refine interval_ladder_noOS hk hκ hε0.le hε1 B hL (fun i hi => ?_) (fun i hi => ?_)
  · exact (hMid _ _ (B (2 * i)).2 (B (2 * i + 1)).2 (hLm i (by omega)) (hM i (by omega))).1
  · have hL' := hLm (i + 1) (by omega)
    rw [show 2 * (i + 1) = 2 * i + 2 by ring] at hL'
    exact (hMid _ _ (B (2 * i + 2)).2 (B (2 * i + 1)).2 hL' (hM i (by omega))).2

/-- `arb_blocks` with the middle input `MiddleWinAt` at `θ = kTheta κ ε k`: the circuit is `X`, then the blocks
`B 0, …, B (2k − 4)`, then `Y`. Every `L` block `B (2i)` has strong 2-error `≤ kEpsTwo κ ε k` and `m ≤ η`; every
`M` block `B (2i + 1)` has `N` windows in `Pw`. Then the circuit has strong `k`-error `≤ ε`. -/
theorem arb_blocks_win {k : ℕ} {κ ε : ℝ} {Pw : List (Edge n) → Prop} {N : ℕ} {η : ℝ} (B : ℕ → List (Edge n))
    (X Y : List (Edge n)) {M : ℕ} (S : Fin M → Edge n)
    (hk : 3 ≤ k) (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMid : MiddleWinAt n q k Pw (kTheta κ ε k) N η)
    (hL : ∀ i, i < k - 1 → SErrLe (lawAvg (q := q) (B (2 * i)).get) 2 (kEpsTwo κ ε k) ∧
      MErrLe (q := q) (B (2 * i)).get η)
    (hM : ∀ i, i < k - 2 → HasWindows (B (2 * i + 1)).get N Pw)
    (hS : List.ofFn S = X ++ (List.ofFn fun i : Fin (2 * k - 3) => B i).flatten ++ Y) :
    SErrLe (lawAvg (q := q) S) k ε := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  rw [kEpsTwo_eq hκ0] at hL
  have hrun : SErrLe (lawAvg (q := q) (run (fun i => listSeg (B i)) 0 (2 * k - 3)).2) k ε :=
    interval_win (by omega) hκ hε0 hε1 hMid _ (fun i hi => (hL i (by omega)).1)
      (fun i hi => (hL i (by omega)).2) (fun i hi => hM i (by omega))
  have hsplit : (⟨M, S⟩ : Seg n) = ((listSeg X).cat (run (fun i => listSeg (B i)) 0 (2 * k - 3))).cat (listSeg Y) := by
    rw [seg_eq_iff, ofFn_seg_cat, ofFn_seg_cat, ofFn_listSeg, ofFn_listSeg, ofFn_run_listSeg]
    exact hS
  show SErrLe (lawAvg (q := q) (⟨M, S⟩ : Seg n).2) k ε
  rw [hsplit]
  exact sErrLe_cat_sandwich _ _ _ hrun

/-- `arbWindowsK_ofOS` with the middle input `MiddleWinAt` at `θ = kTheta κ ε k` for the window class `Pw` of the
schedule. With `ε_L = min (kEpsTwo κ ε k) η` and `K2Windows n q Pw R₂`, a schedule with
`R ≥ (k − 1)(R₂ ε_L + 1) + (k − 2) N` disjoint windows in `Pw` has strong `k`-error `≤ ε`. -/
theorem arbWindowsK_win (n q k : ℕ) (Pw : List (Edge n) → Prop) (R₂ : ℝ → ℝ) (κ ε : ℝ)
    (N : ℕ) (η : ℝ) (R M : ℕ) (S : Fin M → Edge n) (hn : 2 ≤ n) (hq : 2 ≤ q) (hk : 3 ≤ k) (hκ : 136 ≤ κ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMid : MiddleWinAt n q k Pw (kTheta κ ε k) N η) (hK2 : K2Windows n q Pw R₂)
    (hη : 0 < η) (hR₂ : 0 ≤ R₂ (min (kEpsTwo κ ε k) η)) (hS : HasWindows S R Pw)
    (hR : ((k : ℝ) - 1) * (R₂ (min (kEpsTwo κ ε k) η) + 1) + ((k : ℝ) - 2) * N ≤ R) :
    SErrLe (lawAvg (q := q) S) k ε := by
  -- `hn`, `hq` are not needed (the middle input is a hypothesis); kept for the uniform signature.
  have _hnq := And.intro hn hq
  obtain ⟨hT0, hT1⟩ := kEpsTwo_mem (k := k) hκ hε0 hε1
  have hE0 : 0 < min (kEpsTwo κ ε k) η := lt_min hT0 hη
  have hE1 : min (kEpsTwo κ ε k) η ≤ 1 := (min_le_left _ _).trans hT1
  set sL := ⌈R₂ (min (kEpsTwo κ ε k) η)⌉₊
  have hcount : (k - 1) * sL + (k - 2) * N ≤ R := by
    have := (blocks_count_le_ceil hk hR₂ N).trans hR
    exact_mod_cast this
  have hc : (2 * k - 3 + 1) / 2 * sL + (2 * k - 3) / 2 * N = (k - 1) * sL + (k - 2) * N := by
    rw [show (2 * k - 3 + 1) / 2 = k - 1 by omega, show (2 * k - 3) / 2 = k - 2 by omega]
  have hS' : HasWindowsL (List.ofFn S) (((k - 1) * sL + (k - 2) * N) + (R - ((k - 1) * sL + (k - 2) * N))) Pw := by
    rw [Nat.add_sub_cancel' hcount]; exact hS
  obtain ⟨l₁, l₂, hl, h₁, -⟩ := hasWindowsL_split _ _ _ hS'
  rw [← hc] at h₁
  obtain ⟨B, rest, rfl, hB⟩ := exists_blocks Pw sL N (2 * k - 3) l₁ h₁
  refine arb_blocks_win B [] (rest ++ l₂) S hk hκ hε0 hε1 hMid (fun i hi => ?_) (fun i hi => ?_) ?_
  · have hw := hB (2 * i) (by omega)
    simp only [show 2 * i % 2 = 0 by omega, ↓reduceIte] at hw
    have h2 := (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe (B (2 * i)).get 2 _).1
      (hK2 _ hE0 hE1 _ _ (B (2 * i)).get ((hasWindows_get_iff _ _ _).2 hw) (Nat.le_ceil _))
    exact ⟨sErrLe_mono h2 (min_le_left _ _), mErrLe_mono (mErrLe_of_sErrLe_two h2) (min_le_right _ _)⟩
  · have hw := hB (2 * i + 1) (by omega)
    simp only [show (2 * i + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte] at hw
    exact (hasWindows_get_iff _ _ _).2 hw
  · rw [hl]; simp only [List.nil_append, List.append_assoc]

end StrongKDesign

end
