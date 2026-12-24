import StrongKDesign.LadderStatement
import Mathlib.Basic.Real.Basic

/-!
# The accuracy ladder of the strong `k`-design interval induction: constants: superseded part

Declarations moved from `Designs/Lift/StrongKDesign/LadderStatement.lean`; what the main line still uses is there.

## Main declarations

* `kEpsL`
-/

noncomputable section

namespace StrongKDesign

/-- The accuracy of the `L` blocks: `ε_L = min(ε_2, η θ)`. -/
def kEpsL (κ ε : ℝ) (k : ℕ) (η : ℝ → ℝ) : ℝ := min (kEpsTwo κ ε k) (η (kTheta κ ε k))

end StrongKDesign
