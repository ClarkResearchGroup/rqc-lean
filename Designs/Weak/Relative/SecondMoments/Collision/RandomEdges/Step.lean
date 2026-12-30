import Designs.Graphs.EdgeWeight
import Designs.TwoCopies.VoterReduction.ConnectedBlocksWindows
import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# One random edge acting on coefficients

`edgeStep q w` is the action of one random edge of law `w` on coefficients in `setBasis`. It is monotone
(`edgeStep_mono`).
-/

open Finset StrongDesign StrongKDesign

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-! ## One random edge -/

/-- One random edge of law `w` on coefficients in `setBasis`. -/
def edgeStep (q : ℝ) (w : Edge n → ℝ) (c : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ e, w e * setStep q (toGate e) c A

theorem setStep_mono {q : ℝ} (hq : 1 < q) (e : Gate n) : Monotone (setStep q e) := by
  intro c d h A
  unfold setStep
  split_ifs
  · exact h A
  · exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) (moveRate_pos hq).le

theorem edgeStep_mono {q : ℝ} (hq : 1 < q) {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) : Monotone (edgeStep q w) :=
  fun _ _ h A => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (setStep_mono hq (toGate e) h A) (hw e)

end BlockEquilibration.Collision

end
