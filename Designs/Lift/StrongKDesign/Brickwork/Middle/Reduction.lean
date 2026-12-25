import StrongDesign.Brickwork.GridDBrick
import StrongKDesign.Hyp
import StrongKDesign.Middle.Reduction
import StrongKDesign.Middle.SweepBrickwork

/-!
# The `(1,1)` error of a reversed random circuit

The law of the reversed gate list `rev W` is the inverse law of `W`, and `MErrLe` bounds the `(1,1)` error for the law
and for its inverse. So a bound for `W` is a bound for `rev W`. This gives the mirror half (`W` reversed, then the
schedule reversed) of the middle statements from the forward half; see `StrongKDesign/Middle/ArbReverse.lean` and
`StrongKDesign/Middle/MiddleWin.lean`. The corresponding reduction for brickwork, `middleBrickwork_of_entropy`, is in
`Misc/Designs/StrongKDesign/Brickwork/Middle/Reduction.lean`.

## Main results

* `mErrLe_rev`: `MErrLe W ε → MErrLe (rev W) ε`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-- The law of `rev W` is the inverse law of `W` and conversely, so `m(ν_{rev W}) = m(ν_W)`. -/
theorem mErrLe_rev {L : ℕ} {W : Fin L → Edge n} {ε : ℝ} (h : MErrLe (q := q) W ε) : MErrLe (q := q) (rev W) ε := by
  refine ⟨?_, ?_⟩
  · rw [← lawInvAvg_eq_lawAvg_rev]; exact h.2
  · rw [lawInvAvg_eq_lawAvg_rev, show rev (rev W) = W from funext fun k => by simp [rev]]; exact h.1

end StrongKDesign
