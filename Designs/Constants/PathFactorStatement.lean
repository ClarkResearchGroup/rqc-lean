import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Constants of the averaged bisection: definitions

This file imports only Mathlib and is part of the audit surface. It holds the two constants of the averaged
bisection of `Designs/KCopies/Step3RegionsToAll/Bisection.lean` that appear in Statement-file constants
(`Designs/Constants/PairDefectStatement.lean`):

* `pfW q k = max 5 ⌈log_q (896 k²)⌉`, the base overlap `w₀`;
* `pfGamma = e^{33/32}`, the bisection constant (at most `2.81`, `pfGamma_le`).
-/

noncomputable section

namespace StrongKDesign

/-- The base overlap `w₀ = max 5 ⌈log_q (896 k²)⌉`. -/
def pfW (q k : ℕ) : ℕ := max 5 (Nat.clog q (896 * k ^ 2))

/-- The bisection constant `Γ = e^{33/32} ≤ 2.81`. -/
def pfGamma : ℝ := Real.exp (33 / 32)

end StrongKDesign

end
