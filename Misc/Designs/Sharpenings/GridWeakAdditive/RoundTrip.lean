import Designs.Operational.AdditiveFromRelative
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites
import Misc.Designs.Sharpenings.TorusWeakRel.Test
import Misc.Designs.Sharpenings.WeakAdditiveSharp.Matchings

/-!
# Two queries: additive error from the relative error of the circuit and its reversal, and more gates do no harm

* `isWeakDesign_two_of_roundTrip`: if the circuit `S` followed by its reversal, and the reversal followed by `S`, have
  relative error `ε²`, then `S` is a weak 2-design with additive error `ε`, also against adaptive queries.
* `isWeakDesign_append`, `weakErrLe_append`: gates added at the end of a circuit do not increase the additive error.
-/

noncomputable section

namespace StrongDesign.GridAdditive

open StrongKDesign (WeakErrLe lawAvg)
open ApproxDesign (IsWeakDesign IsRelativeDesign circuitLaw)

variable {n q : ℕ}

theorem isWeakDesign_two_of_roundTrip (hn : 2 ≤ n) (hq : 2 ≤ q) (S : List (Edge n)) (hS : EveryTouched S.get) {ε : ℝ}
    (hε : 0 < ε) (h1 : IsRelativeDesign (circuitLaw q (S ++ S.reverse).get) 2 (ε ^ 2))
    (h2 : IsRelativeDesign (circuitLaw q (S.reverse ++ S).get) 2 (ε ^ 2)) :
    IsWeakDesign (circuitLaw q S.get) 2 ε := by
  sorry

theorem isWeakDesign_append (hq : 1 ≤ q) (S S' : List (Edge n)) {k : ℕ} {ε : ℝ}
    (h : IsWeakDesign (circuitLaw q S.get) k ε) : IsWeakDesign (circuitLaw q (S ++ S').get) k ε := by
  sorry

theorem weakErrLe_append (hq : 1 ≤ q) (S S' : List (Edge n)) {k : ℕ} {ε : ℝ}
    (h : WeakErrLe (lawAvg (q := q) S.get) k ε) : WeakErrLe (lawAvg (q := q) (S ++ S').get) k ε := by
  sorry

end StrongDesign.GridAdditive

end
