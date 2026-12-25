import Designs.TwoCopies.MeasurableError.Proof
import Misc.Designs.StrongDesign.MeasurableStatement
import Misc.Designs.StrongDesign.ProofRandomStrong
import RqcLean.Channel.Dilation
import Designs.TwoCopies.MeasurableError.Statement
import Designs.TwoCopies.Criteria.RandomEdgeSameTypes
import Designs.TwoCopies.WeightFunction.WindowDesigns
import Designs.TwoCopies.WeightFunction.WeightRandomBlocksUnit
import Designs.TwoCopies.WeightFunction.CutConstants
import Misc.Designs.StrongDesign.RandomEdge.ProofStrong
import Misc.Designs.StrongDesign.RandomEdge.StrongStatement
import Misc.Designs.StrongDesign.ProofStrong

/-!
# Superseded strong 2-designs in measurable error: proofs

Proves `StrongDesignRandomEdgeDegMeas` (`Misc/Designs/StrongDesign/MeasurableStatement.lean`) from
`strongDesignRandomEdgeDeg` by `annMeasErr_le_of_annAdvantage` (`Designs/TwoCopies/MeasurableError/Proof.lean`).

## Main results

* `strongDesignRandomEdgeDegMeas : StrongDesignRandomEdgeDegMeas`.
* `strongDesignRandomEdgeMeas : StrongDesignRandomEdgeMeas` (from `strongDesignRandomEdge`, by the same transfer).
* `strongDesignTheoremMeas : StrongDesignTheoremMeas` (from `strongDesignTheorem` by `measErrLe_of_advantage`).
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongDesign

variable {n q : ℕ}

theorem strongDesignRandomEdgeDegMeas : StrongDesignRandomEdgeDegMeas := by
  intro n q _ G _ w Δ lam wmin ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 T h13 h14 Q₁ Q₂ α κ Ω _ _ _ _ _ c
  exact annMeasErr_le_of_annAdvantage w T Q₁ Q₂
    (strongDesignRandomEdgeDeg n q G w Δ lam wmin ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 T h13 h14 Q₁ Q₂) c

/-! ## Strong designs in measurable error -/

theorem strongDesignRandomEdgeMeas : StrongDesignRandomEdgeMeas := by
  intro n q _ w chat ε h1 h2 h3 h4 h5 h6 h7 h8 T h9 h10 Q₁ Q₂ α κ Ω _ _ _ _ _ c
  exact annMeasErr_le_of_annAdvantage w T Q₁ Q₂
    (strongDesignRandomEdge n q w chat ε h1 h2 h3 h4 h5 h6 h7 h8 T h9 h10 Q₁ Q₂) c

theorem strongDesignTheoremMeas : StrongDesignTheoremMeas := by
  intro n q _ L R S f ε h1 h2 h3 h4 h5 h6 h7
  exact measErrLe_of_advantage (strongDesignTheorem n q L R S f ε h1 h2 h3 h4 h5 h6 h7)

end StrongDesign
