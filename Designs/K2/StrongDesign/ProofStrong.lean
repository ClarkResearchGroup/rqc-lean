import StrongDesign.BridgeBE
import StrongDesign.StrongAssembly

/-!
# Proofs of the statements of `StrongDesign/StrongStatement.lean`

`sameTypeWindows` (`BridgeBE.lean`) is `theorem1Same` with the relative-error bound of
`BlockEquilibration.designCorollary`. The four strong-design theorems combine it with the mixed-type bounds
(`StrongAssembly.lean`).
-/

namespace StrongDesign

/-- Strong 2-design, Theorem 3b route. -/
theorem strongDesignTheorem : StrongDesignTheorem := strongDesignTheorem_of sameTypeWindows

/-- Strong 2-design for any architecture, Theorem 3a route. -/
theorem strongDesignUniversal : StrongDesignUniversal := strongDesignUniversal_of sameTypeWindows

/-- Strong 2-design for 2D brickwork. -/
theorem strongDesignGrid : StrongDesignGrid := strongDesignGrid_of sameTypeWindows

/-- Strong 2-design on graphs of bounded degree, Theorem W route. -/
theorem strongDesignBoundedDegree : StrongDesignBoundedDegree := strongDesignBoundedDegree_of sameTypeWindows

end StrongDesign
