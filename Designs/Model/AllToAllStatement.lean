import Designs.Model.WindowsStatement
import Designs.Constants.AnyGraphStatement
import Designs.Model.PathGapStatement
import Designs.Model.TwoQueries.RandomEdgeStatement
import Designs.Model.TwoQueries.SameTypeTimeStatement
import Designs.Model.TwoQueries.DesignStatement

/-!
# All-to-all random circuits: the i.i.d. law

This file imports only Mathlib (through `Designs/Model/WindowsStatement.lean`,
`Designs/Constants/AnyGraphStatement.lean`, `Designs/Model/PathGapStatement.lean` and the Statement files of
`StrongDesign`) and is part of the audit surface. It defines the circuit law shared by the all-to-all, random-edge and
star statements (`Misc/Designs/Architectures/AllToAll/{AllToAllAnnealedStatement, AllToAllWitnessStatement}.lean`, `RandomEdgeStatement.lean`,
the `RandomEdges` and `Star` Statement files) and by the general middle machinery (`Designs/KCopies/Averages/RandomEdge.lean`,
`Designs/Strong/Additive/HigherMoments/RandomEdges/`).

The circuit: `n` qudits of local dimension `q` and `T` two-qudit gates. Gate `t` acts on a pair of distinct qudits
chosen uniformly at random (an ordered pair, each with probability `1/(n(n − 1))`) and is a Haar-random unitary on
`U(q²)`; all pair choices and all gates are independent.

## Main definitions

* `unifW n`: the uniform weight `1/(n(n − 1))` on ordered pairs of distinct sites.
* `iidLaw n q T`: the law of the circuit of `T` i.i.d. uniformly random pairs with Haar gates, the mixture
  `∑_S w(S) ν_S` over all schedules `S : Fin T → Edge n` (`schedWeight`, `RandomEdgeStatement.lean`).
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The uniform weight on the `n (n − 1)` ordered pairs of distinct sites. -/
def unifW (n : ℕ) : Edge n → ℝ := fun _ => 1 / ((n : ℝ) * (n - 1))

/-- The law of the circuit of `T` gates on i.i.d. uniformly random ordered pairs of distinct sites, with i.i.d.
Haar gates on `U(q²)`: the mixture of the fixed-schedule laws `lawAvg S` with weights `schedWeight (unifW n) S`. -/
def iidLaw (n q T : ℕ) : Avg n q :=
  fun f => ∑ S : Fin T → Edge n, schedWeight (unifW n) S * lawAvg (q := q) S f

end StrongKDesign
