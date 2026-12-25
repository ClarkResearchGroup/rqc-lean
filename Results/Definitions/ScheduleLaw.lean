import Results.Definitions.Laws
import Designs.Model.TwoQueries.CriteriaStatement

/-!
# The law of a circuit with a random schedule

* `scheduleLaw q X`: the schedule is drawn from `X : RandomSchedule n`, and the gates are independent Haar unitaries.

A schedule is the list of the pairs of sites on which the gates act, the first gate first. The laws of a fixed
schedule and of independent random edges are in `Results/Definitions/Laws.lean`. This file has definitions only.
-/

open MeasureTheory

noncomputable section

namespace ApproxDesign

open StrongDesign

variable {n : ℕ}

/-- The law of a circuit whose schedule is drawn from `X`, independently of the gates. -/
def scheduleLaw (q : ℕ) (X : RandomSchedule n) : Measure (UG (Reg n q)) :=
  ∑ ω, ENNReal.ofReal (X.prob ω) • circuitLaw q (X.sched ω).get

end ApproxDesign
