import StrongKDesign.RandomEdge.MatchedLog.TwoSites
import StrongKDesign.RandomEdge.Chan

/-!
# Two sites: superseded part

The part of `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/TwoSites.lean` that the main line does not use.

## Main declarations

* `aFwdLe_two`
-/

noncomputable section

namespace StrongKDesign
open StrongDesign

/-! ## Two sites -/

section Two
variable {q : ℕ}
open Matrix

/-- On two sites one gate has parallel error `0`. -/
theorem aFwdLe_two {w : Edge 2 → ℝ} (hw1 : ∑ e, w e = 1) (k : ℕ) :
    AFwdLe (iidLawW 2 q w 1) k 0 := by
  intro p p' _ α Ω _ _ _ t
  have h : ∀ X : Matrix (PReg 2 q p p' × α) (PReg 2 q p p' × α) ℂ, annChanW p p' α w 1 X = haarCE p p' α X := by
    intro X
    have e1 : annChanW p p' α w 1 X = avgGateCEw p p' α w X := by simp [annChanW]
    rw [e1, avgGateCEw_apply]
    simp only [gateCE_two, ← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
  show (1 / 2 : ℝ) * ∑ o, |iidLawW 2 q w 1 (fun U => parProb t U o) - haarLaw (fun U => parProb t U o)| ≤ 0
  simp only [iidLawW_parProb, haarLaw_parProb, h, sub_self, abs_zero, Finset.sum_const_zero, mul_zero, le_refl]

end Two

end StrongKDesign

end
