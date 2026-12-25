import Designs.TwoCopies.WeightFunction.WindowDesigns
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.ConflictCounts.FixedSchedule
import Designs.TwoCopies.ConflictCounts.WindowTools
import Misc.Designs.StrongDesign.StrongAssembly
import Misc.Designs.StrongDesign.StrongStatement

/-!
# Proofs of the statements of `Designs/Model/TwoQueries/DesignStatement.lean` (part not on the main line)

Split off from `Designs/TwoCopies/WeightFunction/WindowDesigns.lean`, which keeps what the main line uses.

`strongDesignTheorem` combines `sameTypeWindows` (`Designs/TwoCopies/VoterReduction/ConnectedBlocksBridge.lean`) with
the mixed-type bound from Corollary 3b (`strongDesignTheorem_of`, `Misc/Designs/StrongDesign/StrongAssembly.lean`).
-/

namespace StrongDesign

/-- Strong 2-design, Theorem 3b route. -/
theorem strongDesignTheorem : StrongDesignTheorem := strongDesignTheorem_of sameTypeWindows

end StrongDesign
