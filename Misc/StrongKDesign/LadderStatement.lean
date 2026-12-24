import StrongKDesign.LadderStatement
import Mathlib.Basic.Real.Basic

/-!
# The accuracy ladder of the strong `k`-design interval induction: accuracy of the 2-design blocks

The part of `Designs/Lift/StrongKDesign/LadderStatement.lean` that the main line does not use.

The strong 2-design blocks need `s_2 ≤ ε_2` (`kEpsTwo`) and `m ≤ η θ`, the target of the middle theorem at `θ = kTheta`,
so their accuracy is `ε_L = min(ε_2, η θ)`.

## Main definitions

* `kEpsL κ ε k η = min(kEpsTwo, η kTheta)`.
-/

noncomputable section

namespace StrongKDesign

/-- The accuracy of the `L` blocks: `ε_L = min(ε_2, η θ)`. -/
def kEpsL (κ ε : ℝ) (k : ℕ) (η : ℝ → ℝ) : ℝ := min (kEpsTwo κ ε k) (η (kTheta κ ε k))

end StrongKDesign
