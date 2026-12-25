import ApproxDesign.Statement
import StrongDesign.CoreStatement
import StrongDesign.RandomEdge.Statement

/-!
# The laws of random circuits: definitions

`n` qudits of dimension `q`, and independent Haar unitaries in `U(q²)` as gates. An ensemble is a measure on the unitary
group (`ApproxDesign/Statement.lean`).

* `circuitLaw q S`: the gates act on the pairs of the fixed schedule `S : Fin L → Edge n`, first gate first.
* `randomEdgeLaw q w T`: `T` gates on independent random pairs, each drawn with the probabilities `w`.
* `scheduleLaw q X`: the schedule itself is random, `X : RandomSchedule n`.

This file imports only Mathlib and Statement files. It has definitions only.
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

/-- The law of a circuit whose schedule is drawn from `X`, independently of the gates. -/
def scheduleLaw (q : ℕ) (X : RandomSchedule n) : Measure (UG (Reg n q)) :=
  ∑ ω, ENNReal.ofReal (X.prob ω) • circuitLaw q (X.sched ω).get

end ApproxDesign
