import Designs.TwoCopies.WeightFunction.WeightRandomEdges
import Misc.Designs.StrongDesign.Potential.CutGain
import Misc.Designs.StrongDesign.RandomEdge.Statement
import Misc.Designs.StrongDesign.RandomEdge.TheoremU

/-!
# Proof of the explicit Theorem U

`theoremUTau : TheoremUTau` (`RandomEdgeStatement.lean`): `theoremUTau_of` (`TheoremU.lean`) with Lemma B(b)
(`lemmaBb`, `Misc/Designs/StrongDesign/Potential/CutGain.lean`). The other Props of `RandomEdgeStatement.lean` are proved
in their own files:
`annealedReduction` (`Designs/TwoCopies/Criteria/RandomEdgeReduction.lean`), `theoremU`, `lemmaBa`,
`theoremUSparsestTau` (`TheoremU.lean`), `lemmaBb`
(`Misc/Designs/StrongDesign/Potential/CutGain.lean`), `propR1`, `propR4` (`PropR.lean`), `completeK1`, `completeK1Tau`
(`CompleteK1.lean`).
-/

namespace StrongDesign

/-- Theorem U, explicit form for maximum degree `Δ`. -/
theorem theoremUTau : TheoremUTau := theoremUTau_of lemmaBb

end StrongDesign
