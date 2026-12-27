import Designs.Operational.RelativeForms
import Designs.Operational.Strong
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.Collision.Main
import Results.Weak.Relative.Anticoncentration

/-!
# Anticoncentration gives a weak 2-design with relative error: proof for circuits

* `momentBetween_of_relDev`: a bound on all relative deviations of the label chain bounds the two-copy channel of the
  circuit in the completely positive order, if every site has a gate.
* `relDev_plus_le_of_meanCollision`: the deviation of the label chain at the labels that are all `+` is at most the
  relative deviation of the mean collision probability on any input. For sites without a gate this is an inequality.
* `anticoncentrationRelative` proves `ApproxDesign.AnticoncentrationRelative`.
-/

noncomputable section

namespace BlockEquilibration.Collision

open StrongDesign

variable {n q : ℕ}

theorem momentBetween_of_relDev (hn : 1 ≤ n) (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) {ε : ℝ}
    (h : ∀ a b : Config n, parity a = parity b → |relDev (q : ℝ) S a b| ≤ ε) :
    MomentBetween (q := q) S (1 - ε) (1 + ε) := by sorry

theorem relDev_plus_le_of_meanCollision (hn : 1 ≤ n) (hq : 2 ≤ q) {L : ℕ} (S : Fin L → Edge n) (x : Reg n q) {M : ℝ}
    (h : ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x ≤ (1 + M) * (2 / ((q : ℝ) ^ n + 1))) :
    relDev (q : ℝ) (toGateList S) (plus : Config n) plus ≤ M := by sorry

theorem anticoncentrationRelative : ApproxDesign.AnticoncentrationRelative := by sorry

end BlockEquilibration.Collision

end
