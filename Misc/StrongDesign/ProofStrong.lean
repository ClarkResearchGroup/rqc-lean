import StrongDesign.ProofStrong
import StrongDesign.BridgeBE
import StrongDesign.Core.Windows
import StrongDesign.StrongAssembly
import Misc.StrongDesign.StrongAssembly
import Misc.StrongDesign.StrongStatement

/-!
# Proofs of the statements of `StrongDesign/StrongStatement.lean` (part not on the main line)

Split off from `Designs/K2/StrongDesign/ProofStrong.lean`, which keeps what the main line uses.

`sameTypeWindows` (`BridgeBE.lean`) is `theorem1Same` with the relative-error bound of
`BlockEquilibration.designCorollary`. `strongDesignTheorem` and `strongDesignBoundedDegree` combine it with the
mixed-type bounds (`StrongAssembly.lean`). `strongDesignUniversal` is `wallBlocks` with the wall function `f = 1`: a
connected window meets at least one conflict from every non-absorbed set (`wallCost_pos`).
-/

namespace StrongDesign

/-- Strong 2-design, Theorem 3b route. -/
theorem strongDesignTheorem : StrongDesignTheorem := strongDesignTheorem_of sameTypeWindows

end StrongDesign
