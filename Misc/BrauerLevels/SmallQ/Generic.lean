import Mathlib
import Misc.BrauerLevels.SmallQ.GenericStatement
import BrauerLevels.Generic.Basis

/-!
# Proposition strata (c): `Ŷ_π = Y_π` for `q > t-1` (note §5, L310)

Proof of `Misc/BrauerLevels/SmallQ/GenericStatement.lean`; line numbers refer to
`BrauerLevels/note/main.tex`.

Main result: `strataGeneric : StrataGeneric`. §4 and §5 share `genU` and `blockCfg`. `Ŷ_π = (𝒮_π ∩ T) ⊖ (U_π ∩ T)` by definition, which is `Y_π` by
Theorem 4.1(d) (`genericY`, L245).
-/

namespace BrauerLevels

variable {N : ℕ}

theorem strataGeneric : StrataGeneric (N := N) := fun _ hq _ ht π =>
  ((genericY _ hq _ ht π).2).symm

end BrauerLevels
