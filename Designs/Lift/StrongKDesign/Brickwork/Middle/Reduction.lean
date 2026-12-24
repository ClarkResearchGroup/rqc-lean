import StrongDesign.Brickwork.GridDBrick
import StrongKDesign.Hyp
import StrongKDesign.Middle.Reduction
import StrongKDesign.Middle.SweepBrickwork

/-!
# `MiddleBrickwork` from a forward entropy bound

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P1 (mirror case) and the interface to P12. Notation of
`StrongKDesign/Middle/LawCE.lean` and `StrongKDesign/Middle/Reduction.lean`: `chanList p p' α l` is the composition
of the gate twirls along the edge list `l` (head first), and `EntropyLe n q p p' l θ` says
`D(Φρ ‖ E Φρ) ≤ 2θ²` for `Φ = chanList l`, every finite reference and every positive definite state `ρ`.

`middle_of_Drel` (`Reduction.lean`) needs an entropy bound for the forward channel (`W`, then the brickwork `T`) and
one for the mirror channel (`W` reversed, then `T` reversed). This file removes the mirror hypothesis for brickwork:

* the gates of one brickwork layer are pairwise disjoint, so their twirls commute and a reversed layer acts like the
  layer itself (`chanList_reverse_of_pairwise`);
* hence reversed brickwork of depth `T` in the order `σ` acts like brickwork of depth `T` in the reversed order
  `revOrder D T σ` (`chanList_brickwork_reverse`), which is again a periodic brick order (`isBrickOrder_revOrder`);
* `rev W` satisfies `MErrLe` whenever `W` does (`mErrLe_rev`), since the law of `rev W` is the inverse law of `W`.

## Main results

* `mErrLe_rev`: `MErrLe W ε → MErrLe (rev W) ε`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The interface for P12 -/

/-- The law of `rev W` is the inverse law of `W` and conversely, so `m(ν_{rev W}) = m(ν_W)`. -/
theorem mErrLe_rev {L : ℕ} {W : Fin L → Edge n} {ε : ℝ} (h : MErrLe (q := q) W ε) : MErrLe (q := q) (rev W) ε := by
  refine ⟨?_, ?_⟩
  · rw [← lawInvAvg_eq_lawAvg_rev]; exact h.2
  · rw [lawInvAvg_eq_lawAvg_rev, show rev (rev W) = W from funext fun k => by simp [rev]]; exact h.1

end StrongKDesign
