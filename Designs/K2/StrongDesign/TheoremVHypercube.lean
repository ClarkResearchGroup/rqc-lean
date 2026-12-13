import StrongDesign.TheoremVCor
import StrongDesign.HypercubeWall

/-!
# Theorem V: the strong 2-design on the hypercube

Combines `strongDesignHypercube_of` (`TheoremVCor.lean`) with Lemma C(d), `hypercubeWall` (`HypercubeWall.lean`).

## Main results

* `strongDesignHypercube : StrongDesignHypercube`.
-/

namespace StrongDesign

theorem strongDesignHypercube : StrongDesignHypercube := strongDesignHypercube_of hypercubeWall

end StrongDesign
