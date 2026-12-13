import StrongDesign.ProofMeasurable
import Misc.StrongDesign.MeasurableStatement
import Misc.StrongDesign.ProofRandomStrong

/-!
# Strong 2-designs from i.i.d. edges of a bounded-degree graph in measurable error: proof

Proves `StrongDesignRandomEdgeDegMeas` (`Misc/StrongDesign/MeasurableStatement.lean`) from
`strongDesignRandomEdgeDeg` by `annMeasErr_le_of_annAdvantage` (`StrongDesign/ProofMeasurable.lean`).

## Main results

* `strongDesignRandomEdgeDegMeas : StrongDesignRandomEdgeDegMeas`.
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

end StrongDesign
