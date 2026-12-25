import StrongDesign.ProofStrong
import StrongDesign.BridgeBE
import StrongDesign.Core.Windows
import StrongDesign.StrongAssembly
import Misc.Designs.StrongDesign.StrongAssembly
import Misc.Designs.StrongDesign.StrongStatement

/-!
# Proofs of the statements of `StrongDesign/StrongStatement.lean` (part not on the main line)

Split off from `Designs/K2/StrongDesign/ProofStrong.lean`, which keeps what the main line uses.

`strongDesignTheorem` combines `sameTypeWindows` (`Designs/K2/StrongDesign/BridgeBE.lean`) with the mixed-type bound from
Corollary 3b (`strongDesignTheorem_of`, `Misc/Designs/StrongDesign/StrongAssembly.lean`).
-/

namespace StrongDesign

/-- Strong 2-design, Theorem 3b route. -/
theorem strongDesignTheorem : StrongDesignTheorem := strongDesignTheorem_of sameTypeWindows

end StrongDesign
