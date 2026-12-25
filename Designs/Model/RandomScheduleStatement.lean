import Designs.Model.ErrorStatement
import Designs.Model.TwoQueries.CriteriaStatement

/-!
# The law of a random circuit with an arbitrary random schedule

`StrongDesign.RandomSchedule n` is a finitely supported random list of edges. `randLaw q X` is the law of the circuit
that draws a schedule from `X` and then independent Haar gates on `U(q²)`. Fixed circuits, i.i.d. random edges and
random matchings are special cases (`RandomSchedule.lean`). This file imports only Mathlib (through
the Statement files it imports) and is part of the audit surface.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The law of the circuit with random schedule `X` and i.i.d. Haar gates: the mixture of the laws `lawAvg` of the
schedules of `X`. -/
def randLaw {n : ℕ} (q : ℕ) (X : RandomSchedule n) : Avg n q :=
  fun f => X.mean fun S => lawAvg (q := q) S.get f

end StrongKDesign

end
