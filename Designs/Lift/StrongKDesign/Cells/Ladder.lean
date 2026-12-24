import StrongKDesign.Middle.MiddleWin
import StrongKDesign.Sandwich.Assembly3
import StrongKDesign.ArbProof

/-!
# The interval layout with the middle conclusion for a window class at one `θ`

`interval_gSweep`, `arb_blocks` and `arbWindowsK_ofOS` (`StrongKDesign/Interval.lean`, `StrongKDesign/ArbProof.lean`)
take the middle input as `MiddleGSweep n q k g N η`, for all `θ` and all `g`-sweeps. The ladder uses it at the single
value `θ = kTheta κ ε k` (`= ladder κ ε (k − 3) / 2`, `kTheta_eq`). This file restates the three theorems with the
middle input `MiddleWinAt n q k Pw (kTheta κ ε k) N η` (`StrongKDesign/MiddleArbPinchStatement.lean`) for a window
class `Pw`, with `N`, `η` numbers. `OneSidedSandwich` is discharged by `oneSidedSandwich` as in
`StrongKDesign/NoOS.lean`.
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
