import Results.Definitions.Designs
import Designs.Model.TwoQueries.RandomEdgeStatement

/-!
# The law of a random circuit

The distributions on the unitary group to which the definitions of
`Results/Definitions/Designs.lean` are applied.

* `circuitLaw q S`: the circuit with schedule `S` and independent Haar gates.
* `randomEdgeLaw q w T`: `T` gates on independent random pairs of sites.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign

variable {n : ℕ}

/-- The law of the circuit `S` with independent Haar gates: the probability of a set `A` of unitaries is the probability
that `circuit S g` lies in `A`. -/
def circuitLaw (q : ℕ) {L : ℕ} (S : Fin L → Edge n) : Measure (UG (Reg n q)) :=
  ((gateMeasure q L).map (circuit S)).comap Subtype.val

/-- The law of a circuit of `T` gates on independent random pairs of sites, each drawn with the probabilities `w`. -/
def randomEdgeLaw (q : ℕ) (w : Edge n → ℝ) (T : ℕ) : Measure (UG (Reg n q)) :=
  ∑ S : Fin T → Edge n, ENNReal.ofReal (schedWeight w S) • circuitLaw q S

end ApproxDesign
