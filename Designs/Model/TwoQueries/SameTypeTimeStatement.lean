import Designs.Model.TwoQueries.RandomEdgeStatement

/-!
# Gates on independently sampled edges: thresholds for two queries of the same type (definitions)

This file imports only Mathlib (through the other Statement files of `StrongDesign`) and is an audit surface.

Model (`RandomEdgeStatement.lean`): `w` is a probability vector on ordered pairs of distinct sites; gate `t` is Haar
on `U(q²)` and acts on an independent pair `e_t ∼ w`; `annAdvantage w T` is the advantage of an experiment against
this ensemble of `T` gates, averaged over the pairs. `ĉ` is a sparsest-cut constant of `w`:
`w(∂A) ≥ ĉ |A| (n − |A|)` for every nonempty proper `A`.

Thresholds for two queries of the same type (the threshold for mixed types and the theorem `StrongDesignRandomEdge` with a
sparsest-cut constant are in `Misc/Designs/StrongDesign/RandomEdge/StrongStatement.lean`):

* `randSameTime n q ĉ ε = 2 ((q + 1)/(q − 1))² log(35 n/ε) / (ĉ (n − 1))`, same types (Theorem R of
  `BlockEquilibration` with `c_G = ĉ (n − 1)`, plus the weight of the schedules that leave some site untouched).

`randSameTimeCut n q w_min ε` is the same-type threshold with a cut constant, used by `StrongDesignRandomEdgeVol`
(`Designs/Strong/Additive/SecondMoments/RandomEdges/VolumeStatement.lean`). The bounded-degree form `StrongDesignRandomEdgeDeg` (superseded by
`StrongDesignRandomEdgeVol` with `Ω = omegaDeg λ Δ`, same thresholds) is stated in
`Misc/Designs/StrongDesign/RandomStrongStatement.lean`.
-/

open Real

noncomputable section

namespace StrongDesign

/-- Same-type threshold: `2 ((q + 1)/(q − 1))² log(35 n/ε) / (ĉ (n − 1))`. -/
def randSameTime (n q : ℕ) (chat ε : ℝ) : ℝ :=
  2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * Real.log (35 * n / ε) / (chat * ((n : ℝ) - 1))

/-- Same-type threshold with a cut constant `c_G` (`c_G ≤ w(∂A)` for every non-absorbed `A`):
`2 ((q + 1)/(q − 1))² log(35 n/ε) / c_G`. `randSameTime n q ĉ ε = randSameTimeCut n q (ĉ (n − 1)) ε`. -/
def randSameTimeCut (n q : ℕ) (cG ε : ℝ) : ℝ :=
  2 * (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ 2 * Real.log (35 * n / ε) / cG

end StrongDesign
