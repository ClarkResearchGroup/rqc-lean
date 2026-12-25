import StrongDesign.RandomEdge.TheoremU
import StrongDesign.RandomEdge.LemmaBb
import Misc.Designs.StrongDesign.RandomEdge.Statement
import Misc.Designs.StrongDesign.RandomEdge.TheoremU

/-!
# Proof of the explicit Theorem U

`theoremUTau : TheoremUTau` (`RandomEdgeStatement.lean`): `theoremUTau_of` (`TheoremU.lean`) with Lemma B(b)
(`lemmaBb`, `LemmaBb.lean`). The other Props of `RandomEdgeStatement.lean` are proved in their own files:
`annealedReduction` (`Annealed.lean`), `theoremU`, `lemmaBa`, `theoremUSparsestTau` (`TheoremU.lean`), `lemmaBb`
(`LemmaBb.lean`), `propR1`, `propR4` (`PropR.lean`), `completeK1`, `completeK1Tau` (`CompleteK1.lean`).
-/

namespace StrongDesign

/-- Theorem U, explicit form for maximum degree `Δ`. -/
theorem theoremUTau : TheoremUTau := theoremUTau_of lemmaBb

end StrongDesign
