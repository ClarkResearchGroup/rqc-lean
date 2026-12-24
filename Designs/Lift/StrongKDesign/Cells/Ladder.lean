import StrongKDesign.Middle.MiddleWin
import StrongKDesign.Sandwich.Assembly3
import StrongKDesign.ArbProof

/-!
# The accuracy `kEpsTwo` lies in `(0, 1]`

`kEpsTwo κ ε k` (`StrongKDesign/LadderStatement.lean`) is the last step `ladder κ ε (k − 2)` of the accuracy ladder.
The random-edge proofs use its range (`StrongKDesign/RandomEdge/MatchedLog/`, `StrongKDesign/RandomEdge/LogLog/`). The
interval layout with `k − 1` strong 2-design blocks for a window class is in `Misc/StrongKDesign/Cells/Ladder.lean`.

## Main results

* `kEpsTwo_mem`: `0 < kEpsTwo κ ε k ≤ 1` for `κ ≥ 136` and `0 < ε ≤ 1`.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- `kEpsTwo κ ε k ∈ (0, 1]`. -/
theorem kEpsTwo_mem {κ ε : ℝ} {k : ℕ} (hκ : 136 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < kEpsTwo κ ε k ∧ kEpsTwo κ ε k ≤ 1 := by
  have hκ0 : κ ≠ 0 := by intro h; rw [h] at hκ; norm_num at hκ
  rw [kEpsTwo_eq hκ0]
  exact ⟨ladder_pos (by linarith) hε0 _, ladder_le_one (by linarith) hε0.le hε1 _⟩

end StrongKDesign

end
