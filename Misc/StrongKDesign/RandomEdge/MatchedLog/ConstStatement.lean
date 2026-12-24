import StrongKDesign.RandomEdge.MatchedLog.ConstStatement
import StrongKDesign.RandomEdge.CutStatement

/-!
# The constants of the matched reduction for random edges: definitions: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/RandomEdge/MatchedLog/ConstStatement.lean`; what the main line still uses is there.

## Main declarations

* **`matchedDegC q k D`**: the constant of `RandomEdgeMatchedDegAnyConst`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The constants of the theorems -/

/-- **The constant of the matched reduction at maximum degree at most `D`.** -/
def matchedDegC (q k D : ℕ) : ℝ := matchedLogC q k * (1 + (16 * ((D : ℝ) + 1) + 209))

end StrongKDesign

end
