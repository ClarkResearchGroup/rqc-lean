import Mathlib
import BrauerLevels.SmallQ.GenericStatement
import BrauerLevels.Generic.Basis

/-!
# Proposition strata (c): `Ŷ_π = Y_π` for `q > t-1` (note §5, L310)

Proof of `BrauerLevels/SmallQ/GenericStatement.lean`; line numbers refer to
`BrauerLevels/note/main.tex`.

Main result: `strataGeneric : StrataGeneric`. `Û_π` and `U_π` have the same body, and so do
`blockCfgS` and `blockCfg`. `Ŷ_π = (𝒮_π ∩ T) ⊖ (U_π ∩ T)` by definition, which is `Y_π` by
Theorem 4.1(d) (`genericY`, L245).
-/

namespace BrauerLevels

variable {N : ℕ}

theorem strataGeneric : StrataGeneric (N := N) := fun _ hq _ ht π =>
  ⟨rfl, ((genericY _ hq _ ht π).2).symm, rfl⟩

end BrauerLevels
